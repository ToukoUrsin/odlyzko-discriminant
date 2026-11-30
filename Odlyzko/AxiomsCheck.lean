/-
Copyright 2026 Touko Ursin.
Licensed under the Apache License, Version 2.0; see the file LICENSE.
-/
import Odlyzko.Main
import Odlyzko.Sanity
import Odlyzko.Corollaries.RootDiscrNumeric
import Odlyzko.Corollaries.Explicit
import Odlyzko.Corollaries.Unramified
import Odlyzko.Corollaries.Primes
import Odlyzko.Corollaries.BasicInequality
import Odlyzko.Corollaries.Effective

/-!
# Axiom audit of the headline theorems

Expected: `propext, Classical.choice, Quot.sound` everywhere; in addition
`LiteratureERH.totallyReal_poleRemovedZeta` for the `totallyReal_*` theorems not ending in
`_of_zetaGRH`, and `LiteratureERH.cm_poleRemovedZeta` for the `cm_*` ones.
-/

#print axioms Odlyzko.poitou_of_zetaGRH
#print axioms Odlyzko.log_discr_asymptotic_of_zetaGRH
#print axioms Odlyzko.totallyReal_rootDiscr_asymptotic_of_zetaGRH
#print axioms Odlyzko.rootDiscr_asymptotic_of_zetaGRH
#print axioms Odlyzko.totallyReal_poitou
#print axioms Odlyzko.cm_poitou
#print axioms Odlyzko.totallyReal_rootDiscr_asymptotic
#print axioms Odlyzko.cm_rootDiscr_asymptotic
#print axioms Odlyzko.totallyReal_degree_lt_of_rootDiscr_le
#print axioms Odlyzko.cm_degree_lt_of_rootDiscr_le
#print axioms Odlyzko.totallyReal_const_gt
#print axioms Odlyzko.cm_const_gt
#print axioms Odlyzko.totallyReal_rootDiscr_gt
#print axioms Odlyzko.cm_rootDiscr_gt
#print axioms Odlyzko.log_discr_ge_of_zetaGRH
#print axioms Odlyzko.totallyReal_log_discr_ge
#print axioms Odlyzko.abs_discr_eq_pow_of_isUnramifiedEverywhere
#print axioms Odlyzko.totallyReal_unramified_degree_lt
#print axioms Odlyzko.poitou_primes_of_zetaGRH
#print axioms Odlyzko.basic_inequality_of_zetaGRH
#print axioms Odlyzko.basic_inequality_family
#print axioms Odlyzko.basic_inequality_family_totallyReal
#print axioms Odlyzko.basic_inequality_family_cm
#print axioms Odlyzko.log_discr_effective_of_zetaGRH
#print axioms Odlyzko.totallyReal_rootDiscr_effective
#print axioms Odlyzko.zetaGRH_iff_xi_ne_zero
#print axioms Odlyzko.poitouBound_eq
