import Octopus

/-! The short proof gives the same proposition as `Octopus.octopusInequality`. -/

theorem same_statement : Octopus.OctopusInequality :=
  fun _ _ _ x c f hc hpos => Octopus.Short.octopus x c f hc hpos

#print axioms Octopus.Short.octopus
#print axioms same_statement
#print axioms Octopus.Short.octopus_eq_iff
#print axioms Octopus.Short.defect_ge
#print axioms Octopus.Short.defect_le
#print axioms Octopus.Short.normSq_Dop_eq_iff
#print axioms Octopus.Short.p_eq_zero_of_octopus_eq
#print axioms Octopus.Short.DR_one
#print axioms Octopus.Short.trace_DR
#print axioms Octopus.Short.Dop_coef
#print axioms Octopus.Short.compare
#print axioms Octopus.Short.DR_ext
#print axioms Octopus.Short.DR_ext_sq
#print axioms Octopus.Short.DR_ext_eq_zero_iff
#print axioms Octopus.Short.octopus_eq_iff_hook
#print axioms Octopus.Short.dot_vec
#print axioms Octopus.Short.Q_eq
#print axioms Octopus.Short.closed_form
#print axioms Octopus.Short.closed_form_four
#print axioms Octopus.Short.eigenvalue_two_two
#print axioms Octopus.Short.DR_one_eigenvector
#print axioms Octopus.Short.p_legs_eq_zero
#print axioms Octopus.Short.hook_ker_eq
#print axioms Octopus.Short.hook_mult_zero
#print axioms Octopus.Short.hook_top_eq
#print axioms Octopus.Short.hook_mult_top
#print axioms Octopus.Short.finrank_HH_le
#print axioms Octopus.Short.HH_eq_span
#print axioms Octopus.Short.finrank_HH
#print axioms Octopus.Short.equality_cases
#print axioms Octopus.Short.finrank_equality
#print axioms Octopus.Short.equality_cases_explicit
