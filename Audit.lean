module
-- Module-system port for Palomar. Original source credits are in NOTICE.

public import Paper.Results
public import Paper.Interaction
public import Paper.Blocks

@[expose] public section

/-! Run with `lake env lean Audit.lean`. All claims refer to the original
Goldbach file or to the canonical real expansion of the supplied function. -/

-- Equations and bounds in the original archive
#print axioms MeetBound.of_weights
#print axioms MeetBound.Clean.estimate
#print axioms MeetBound.Clean.tight
#print axioms MobiusPattern.attains
#print axioms Conjectures.LogRank.MobiusPatternMaximum
#print axioms PatternApplication.no_power_saving
#print axioms PatternRows.count
#print axioms PatternRows.dyadic

-- Expansion and extremizers
#print axioms MobiusPaper.zeta_unit
#print axioms MobiusPaper.expand
#print axioms MobiusPaper.coefficient_unique
#print axioms MobiusPaper.step_coeff
#print axioms MobiusPaper.step_patterns
#print axioms MobiusPaper.selector
#print axioms MobiusPaper.four_terms
#print axioms MobiusPaper.selectors
#print axioms MobiusPaper.even_count
#print axioms MobiusPaper.odd_count
#print axioms MobiusPaper.even_refutation
#print axioms MobiusPaper.exact_maximum
#print axioms MobiusPaper.exponential_window

-- Intersection families and equality
#print axioms MobiusPaper.active_inter
#print axioms MobiusPaper.interval
#print axioms MobiusPaper.refined
#print axioms MobiusPaper.minimal
#print axioms MobiusPaper.fewest
#print axioms MobiusPaper.step_single_count
#print axioms MobiusPaper.sharp_one

-- Communication
#print axioms MobiusPaper.factorization
#print axioms MobiusPaper.row_iff
#print axioms MobiusPaper.rank_rows_cost
#print axioms MobiusPaper.one_way_iff
#print axioms MobiusPaper.cost_maximum
#print axioms MobiusPaper.indexing
#print axioms MobiusPaper.two_messages
#print axioms MobiusPaper.separation
#print axioms MobiusPaper.restricted_protocol

-- Reduced matrices
#print axioms MobiusPaper.representatives
#print axioms MobiusPaper.Reps.distinct
#print axioms MobiusPaper.Reps.nonzero
#print axioms MobiusPaper.Reps.restore
#print axioms MobiusPaper.Reps.rank
#print axioms MobiusPaper.Reps.lift
#print axioms MobiusPaper.blocks
#print axioms MobiusPaper.odd_seed
#print axioms MobiusPaper.even_seed
#print axioms MobiusPaper.block_realization
