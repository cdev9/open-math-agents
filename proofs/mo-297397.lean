import OMAStatements.S_mo_297397
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_297397.main := by
  intro N hN
  have h := ArithmeticFunction.sum_Ioc_mul_eq_sum_sum (R := ℤ)
    (ArithmeticFunction.zeta : ArithmeticFunction ℤ) ArithmeticFunction.moebius N
  rw [ArithmeticFunction.coe_zeta_mul_moebius] at h
  have h2 : ∑ n ∈ Finset.Ioc 0 N, OMA.S_mo_297397.M (N / n)
      = ∑ n ∈ Finset.Ioc 0 N, ((ArithmeticFunction.zeta : ArithmeticFunction ℤ) n) *
          ∑ m ∈ Finset.Ioc 0 (N / n), ArithmeticFunction.moebius m := by
    refine Finset.sum_congr rfl ?_
    intro n hn
    have hn0 : n ≠ 0 := by
      simp only [Finset.mem_Ioc] at hn
      omega
    simp [OMA.S_mo_297397.M, ArithmeticFunction.natCoe_apply, ArithmeticFunction.zeta_apply, hn0]
  rw [h2, ← h]
  rw [Finset.sum_eq_single 1]
  · simp
  · intro b _ hb
    simp [ArithmeticFunction.one_apply, hb]
  · intro h1
    exfalso
    apply h1
    simp only [Finset.mem_Ioc]
    omega
