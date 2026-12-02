# The one rule that blanks the theory header's "Maude version" line before a
# comparison or a hash (gate_common.sh: strip_env, strip_env_lines, norm,
# blank_maude_version). The Maude backend and the Haskell oracle print
# "Maude version 3.5.1"; native and proved-only print "Maude version not used
# (native)" and "... (proved-only)". Only a whole line of one of those shapes
# is blanked, to "Maude version #"; nothing else changes. Run with sed -E.
s/^Maude version ([0-9]+\.[0-9]+(\.[0-9]+)?|not used \((native|proved-only)\))$/Maude version #/
