#!/usr/bin/env python3
"""Capture the differential fuzz table for the HughesPJ port.

The table pins the Doc engine (`crates/tamarin-utils/src/pretty_hpj.rs`) to the
real `pretty-1.1.3.6` on thousands of random documents, not only the
hand-written rows of `hpj_cases.tsv`.

The script generates seeded random HughesPJ expressions in the subset that the
test-side `Expr` reader in `pretty_hpj_tests.rs` parses:
- `text`, `char`, `empty`, `zeroWidthText`;
- `nest`, `<>`, `<+>`, `$$`, `$+$`;
- `sep`, `fsep`, `fcat`, `hsep`, `hcat`, `vcat`, `punctuate`.

It also generates the shapes that tamarin's printers build: `ppFun`, tuples,
`ppTerms` around AC operators, and `nestShort'`.

It writes one Haskell `Main` that renders every case with
`Text.PrettyPrint.HughesPJ`, runs it through `scripts/hpj_oracle.sh --file`
(which checks that the compiler ships pretty-1.1.3.6), and writes
`crates/tamarin-utils/src/hpj_fuzz_cases.tsv`.

Usage:
    scripts/capture_hpj_fuzz.py              # default seed and size
    scripts/capture_hpj_fuzz.py --seed 7 --count 1500 --out /tmp/x.tsv

Columns: name, mode (`page` or `oneline`), width, ribbon, doc, expected.
In `expected`, `\\n` is a newline and `\\\\` a backslash, as in
`hpj_cases.tsv`.
"""
import argparse
import os
import random
import subprocess
import sys
import tempfile

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
DEFAULT_OUT = os.path.join(ROOT, "crates/tamarin-utils/src/hpj_fuzz_cases.tsv")
ORACLE = os.path.join(ROOT, "scripts/hpj_oracle.sh")

# The `Expr` reader takes everything between two quote characters, without
# escapes, so no text contains a quote.  `""` is HughesPJ's zero-width text,
# which is not `empty`.
TEXTS = [
    "a", "bb", "ccc", "dddd", "eeeee", "ffffff", "ggggggg", "hhhhhhhhhh",
    "iiiiiiiiiiiiii", "x,", ", ", "&", "\u2227", "\u03b1\u03b2\u03b3", "",
    "(", ")", "<", ">", "f(", "Out(", "~k", "#i", "==>", "senc(",
]
CHARS = ["c", ",", " ", "(", ")", "\u2200"]
# zeroWidthText "" is not `empty` in HughesPJ but is in the port's `text_w`,
# so only non-empty markup is generated (the port never builds the empty one).
ZERO_WIDTH = ["<b>", "</b>", "<span class=k>", "</span>"]
FUNS = ["f", "senc", "h", "pk", "Out", "sign"]
PAGE_WIDTHS = [(110, 73), (100, 67), (40, 27), (24, 16), (16, 11), (10, 7), (6, 4), (8, 8)]


class Gen:
    def __init__(self, rng):
        self.r = rng

    def leaf(self):
        k = self.r.random()
        if k < 0.62:
            return 'text "%s"' % self.r.choice(TEXTS)
        if k < 0.76:
            return "char '%s'" % self.r.choice(CHARS)
        if k < 0.88:
            return "empty"
        return 'zeroWidthText "%s"' % self.r.choice(ZERO_WIDTH)

    def doc(self, depth):
        if depth <= 0 or self.r.random() < 0.22:
            return self.leaf()
        d = depth - 1
        k = self.r.random()
        if k < 0.28:
            op = self.r.choice(["<>", "<+>", "$$", "$+$"])
            return "(%s %s %s)" % (self.doc(d), op, self.doc(d))
        if k < 0.38:
            n = self.r.choice([-3, -2, -1, 1, 2, 3, 4, 6])
            return "(nest %s (%s))" % ("(%d)" % n if n < 0 else str(n), self.doc(d))
        if k < 0.78:
            comb = self.r.choice(["sep", "fsep", "fcat", "hsep", "hcat", "vcat"])
            return "(%s %s)" % (comb, self.lst(d))
        return self.template(d)

    def items(self, depth, lo=0, hi=5):
        n = self.r.randint(lo, hi)
        return [self.doc(depth) for _ in range(n)]

    def lst(self, depth):
        ds = self.items(depth)
        body = "[" + ", ".join(ds) + "]"
        if ds and self.r.random() < 0.3:
            p = self.r.choice(["char ','", 'text ", "', 'text " |"', 'text ";"'])
            return "(punctuate (%s) %s)" % (p, body)
        return body

    def template(self, d):
        t = self.r.choice(["fun", "pair", "ac", "short"])
        if t == "fun":
            # ppFun f ts = text (f ++ "(") <> fsep (punctuate comma ts) <> text ")"
            args = self.items(d, 1, 4)
            return '(text "%s(" <> fsep (punctuate (char \',\') [%s]) <> text ")")' % (
                self.r.choice(FUNS), ", ".join(args))
        if t in ("pair", "ac"):
            # ppTerms sepa 1 lead finish = fcat . (text lead :) . (++[text finish])
            #                              . map (nest 1) . punctuate (text sepa)
            lead, fin, sepa = ("<", ">", ", ") if t == "pair" else ("(", ")", " \u2295 ")
            ts = self.items(d, 1, 4)
            parts = ["nest 1 (%s <> text \"%s\")" % (x, sepa) for x in ts[:-1]]
            parts.append("nest 1 (%s)" % ts[-1])
            return '(fcat [text "%s", %s, text "%s"])' % (lead, ", ".join(parts), fin)
        # nestShort' lead finish body = sep [text lead $$ nest (length lead + 1) body, text finish]
        lead = self.r.choice(["Out(", "!KU(", "St_1("])
        return '(sep [(text "%s" $$ nest %d (%s)), text ")"])' % (lead, len(lead) + 1, self.doc(d))


def haskell_string(s):
    return '"' + s.replace("\\", "\\\\").replace('"', '\\"') + '"'


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--seed", type=int, default=20261211)
    ap.add_argument("--count", type=int, default=600, help="number of random documents")
    ap.add_argument("--out", default=DEFAULT_OUT)
    args = ap.parse_args()

    rng = random.Random(args.seed)
    gen = Gen(rng)
    cases = []  # (name, mode, w, r, expr)
    for i in range(args.count):
        expr = gen.doc(rng.choice([2, 3, 3, 4, 4, 5]))
        wide = rng.choice(PAGE_WIDTHS[:3])
        narrow = rng.choice(PAGE_WIDTHS[3:])
        cases.append(("fuzz_%04d_w%d" % (i, wide[0]), "page", wide[0], wide[1], expr))
        cases.append(("fuzz_%04d_w%d" % (i, narrow[0]), "page", narrow[0], narrow[1], expr))
        if i % 8 == 0:
            cases.append(("fuzz_%04d_oneline" % i, "oneline", 110, 73, expr))

    chunk = 150
    hs = [
        "module Main where",
        "",
        "import Prelude hiding ((<>))",
        "import Text.PrettyPrint.HughesPJ",
        "import System.IO",
        "",
        "esc :: String -> String",
        "esc = concatMap e",
        "  where",
        "    e '\\\\' = \"\\\\\\\\\"",
        "    e '\\n' = \"\\\\n\"",
        "    e '\\t' = error \"tab in a rendering\"",
        "    e c = [c]",
        "",
        "render' :: String -> Int -> Int -> Doc -> String",
        "render' m w r = renderStyle (Style { mode = if m == \"oneline\" then OneLineMode else PageMode",
        "                                   , lineLength = w",
        "                                   , ribbonsPerLine = fromIntegral w / fromIntegral r })",
        "",
        "out :: String -> String -> Int -> Int -> Doc -> IO ()",
        "out name m w r d = putStrLn (name ++ \"\\t\" ++ esc (render' m w r d))",
        "",
    ]
    parts = []
    for c in range(0, len(cases), chunk):
        fname = "part%d" % (c // chunk)
        parts.append(fname)
        hs.append("%s :: IO ()" % fname)
        hs.append("%s = do" % fname)
        for name, mode, w, r, expr in cases[c:c + chunk]:
            hs.append("  out %s %s %d %d (%s)" % (haskell_string(name), haskell_string(mode), w, r, expr))
        hs.append("")
    hs.append("main :: IO ()")
    hs.append("main = do")
    hs.append("  hSetEncoding stdout utf8")
    for p in parts:
        hs.append("  " + p)

    with tempfile.TemporaryDirectory() as tmp:
        src = os.path.join(tmp, "Cases.hs")
        with open(src, "w", encoding="utf-8") as f:
            f.write("\n".join(hs) + "\n")
        proc = subprocess.run([ORACLE, "--file", src], capture_output=True)
        if proc.returncode != 0:
            sys.stderr.write(proc.stderr.decode("utf-8", "replace"))
            sys.exit("hpj_oracle.sh failed (exit %d)" % proc.returncode)
    rendered = {}
    for line in proc.stdout.decode("utf-8").split("\n"):
        if line:
            name, _, text = line.partition("\t")
            rendered[name] = text
    missing = [c[0] for c in cases if c[0] not in rendered]
    if missing:
        sys.exit("the oracle printed no rendering for %d cases, e.g. %s" % (len(missing), missing[0]))

    with open(args.out, "w", encoding="utf-8") as f:
        f.write("# Generated by scripts/capture_hpj_fuzz.py --seed %d --count %d.\n" % (args.seed, args.count))
        f.write("# Expected bytes are pretty-1.1.3.6 (GHC 9.6.7) via scripts/hpj_oracle.sh; do not edit by hand.\n")
        f.write("name\tmode\twidth\tribbon\tdoc\texpected\n")
        for name, mode, w, r, expr in cases:
            f.write("%s\t%s\t%d\t%d\t%s\t%s\n" % (name, mode, w, r, expr, rendered[name]))
    print("wrote %d rows to %s" % (len(cases), os.path.relpath(args.out, ROOT)))


if __name__ == "__main__":
    main()
