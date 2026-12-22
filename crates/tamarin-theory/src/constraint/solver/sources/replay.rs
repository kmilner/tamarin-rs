//! During search, retain the source plan without its intermediate systems.
//! Search computes its cases as usual. Each pass sees an ordered snapshot
//! of the sources with at most one case in the previous pass. Keep just their
//! goals and plans, so replay can run the same matching and refinement code
//! on demand. Every dependency points to an earlier pass, even when a rule
//! can use itself. Only steps running with recording enabled force plans.

use super::{initial_source_cases, refine_one_source, Source};
use crate::constraint::constraints::Goal;
use crate::constraint::solver::context::ProofContext;
use crate::guarded::Guarded;
use crate::prove::ProveError;
use std::sync::Arc;
use tamarin_utils::parallel::SharedOnce;

pub(super) struct Plan {
    template: Arc<ProofContext>,
    step: Step,
    recorded: SharedOnce<Source>,
}

enum Step {
    Initial(Goal),
    Pass(Arc<Plan>, Arc<[Source]>, bool),
    Refine(Arc<Plan>, Arc<[Arc<Guarded>]>),
    Clear(Arc<Plan>),
}

impl Plan {
    pub(super) fn initial(template: Arc<ProofContext>, goal: Goal) -> Arc<Self> {
        Arc::new(Self {
            template,
            step: Step::Initial(goal),
            recorded: SharedOnce::default(),
        })
    }

    fn then(self: Arc<Self>, step: impl FnOnce(Arc<Self>) -> Step) -> Arc<Self> {
        Arc::new(Self {
            template: self.template.clone(),
            step: step(self),
            recorded: SharedOnce::default(),
        })
    }

    pub(super) fn pass(self: Arc<Self>, snapshot: Arc<[Source]>, deduplicated: bool) -> Arc<Self> {
        self.then(|prior| Step::Pass(prior, snapshot, deduplicated))
    }

    pub(super) fn refine(self: Arc<Self>, assumptions: Arc<[Arc<Guarded>]>) -> Arc<Self> {
        self.then(|prior| Step::Refine(prior, assumptions))
    }

    pub(super) fn clear(self: Arc<Self>) -> Arc<Self> {
        self.then(Step::Clear)
    }

    pub(super) fn recorded(&self, caller: &ProofContext) -> Result<&Source, ProveError> {
        self.recorded.get_or_try_init(|| {
            let ctx = self.template.with_swapped_maude(caller.maude.clone());
            match &self.step {
                Step::Initial(goal) => {
                    let (cases, cert) = initial_source_cases(goal, &ctx)?;
                    Ok(Source::eager(goal.clone(), cases).with_cert(cert))
                }
                Step::Pass(prior, snapshot, deduplicated) => {
                    let source = prior.recorded(caller)?.clone();
                    Ok(refine_one_source(&ctx, source, snapshot, *deduplicated)?.0)
                }
                Step::Refine(prior, assumptions) => Ok(prior
                    .recorded(caller)?
                    .clone()
                    .with_assumptions(assumptions)),
                Step::Clear(prior) => Ok(prior.recorded(caller)?.clone().clear_assumptions()),
            }
        })
    }
}
