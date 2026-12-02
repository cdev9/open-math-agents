import OMAStatements.S_mo_402900
import Mathlib

namespace OMA.Aux402900

lemma aux (m s d : ℕ) (hp : Nat.Prime (m + s)) (hm : 7 ≤ m) (hs : 1 ≤ s) (hd1 : 2 ≤ d) (hd7 : d ≤ 7) :
    (m + s) % d ≠ 0 := by
  intro h
  have hdvd : d ∣ m + s := Nat.dvd_of_mod_eq_zero h
  rcases (Nat.dvd_prime hp).mp hdvd with h1 | h1 <;> omega

end OMA.Aux402900

theorem OMA.solution : type_of% @OMA.S_mo_402900.main := by
  intro m hm H
  have h1 := H 1 (by decide)
  have h31 := H 31 (by decide)
  have h33 := H 33 (by decide)
  have h39 := H 39 (by decide)
  have h63 := H 63 (by decide)
  have h91 := H 91 (by decide)
  have h159 := H 159 (by decide)
  have h169 := H 169 (by decide)
  have h219 := H 219 (by decide)
  have h235 := H 235 (by decide)
  have a1 := OMA.Aux402900.aux m 1 2 h1 hm (by norm_num) (by norm_num) (by norm_num)
  have b1 := OMA.Aux402900.aux m 1 3 h1 hm (by norm_num) (by norm_num) (by norm_num)
  have b2 := OMA.Aux402900.aux m 33 3 h33 hm (by norm_num) (by norm_num) (by norm_num)
  have c1 := OMA.Aux402900.aux m 1 5 h1 hm (by norm_num) (by norm_num) (by norm_num)
  have c2 := OMA.Aux402900.aux m 33 5 h33 hm (by norm_num) (by norm_num) (by norm_num)
  have c3 := OMA.Aux402900.aux m 39 5 h39 hm (by norm_num) (by norm_num) (by norm_num)
  have c4 := OMA.Aux402900.aux m 235 5 h235 hm (by norm_num) (by norm_num) (by norm_num)
  have d1 := OMA.Aux402900.aux m 1 7 h1 hm (by norm_num) (by norm_num) (by norm_num)
  have d2 := OMA.Aux402900.aux m 31 7 h31 hm (by norm_num) (by norm_num) (by norm_num)
  have d3 := OMA.Aux402900.aux m 33 7 h33 hm (by norm_num) (by norm_num) (by norm_num)
  have d4 := OMA.Aux402900.aux m 39 7 h39 hm (by norm_num) (by norm_num) (by norm_num)
  have d5 := OMA.Aux402900.aux m 63 7 h63 hm (by norm_num) (by norm_num) (by norm_num)
  have d6 := OMA.Aux402900.aux m 219 7 h219 hm (by norm_num) (by norm_num) (by norm_num)
  refine ⟨?_, ?_, ?_, ?_⟩ <;> omega
