import Hoelder.Tabellenform

open Hoelder Gruppen2048
#check hoelder_complete
#check hoelder_groups
#check hoelder_solvable
#check hoelder_nonsolvable
#check split_count
#check hoelder_table
#check hoelder_by_epi
#check hoelder_images
#check squarefree_count
#print axioms Hoelder.hoelder_complete
#print axioms Hoelder.hoelder_groups
#print axioms Hoelder.hoelder_solvable
#print axioms Hoelder.hoelder_nonsolvable
#print axioms Hoelder.split_count
#print axioms Hoelder.hoelder_table
#print axioms Hoelder.hoelder_by_epi
#print axioms Hoelder.hoelder_images
#print axioms Hoelder.squarefree_count

-- Die vollständige Aussage mit ausmultipliziertem Geradenfaktor.
example (n m : ℕ) (hm : Odd m) (hs : Squarefree m) :
    numberOfGroups (2 ^ n * m) =
      ∑ d ∈ m.divisors, ∑ t ∈ (m/d).divisors,
        (∏ r ∈ t.primeFactors, (r ^ h r (m/d/t) - 1) / (r-1)) *
          W (fun _ => True) n d (m/d/t) :=
  hoelder_groups n hm hs
