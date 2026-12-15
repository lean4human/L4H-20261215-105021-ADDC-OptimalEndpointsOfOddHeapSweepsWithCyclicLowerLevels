import LowerRotation

namespace RussoOdd

open Equiv Equiv.Perm

variable {n : ℕ} (hn : 0 < n)

def targetArray (position : Fin n) : Fin n :=
  if n % 4 = 1 ∧ position.val = n - 2 then slot hn 0
  else if n % 4 = 1 ∧ position.val = n - 1 then slot hn 1
  else slot hn (n - position.val - 1)

def targetState (item : Fin n) : Fin n :=
  if n % 4 = 1 ∧ item.val = 0 then slot hn (n - 1 - 1)
  else if n % 4 = 1 ∧ item.val = 1 then slot hn (n - 1)
  else slot hn (n - item.val - 1)

def quotient (item : Fin n) : Fin n :=
  ((cyclicNet hn (n - 1)) ^ n).symm (targetState hn item)

def endpointOrbit : List (Fin n) :=
  (if n % 4 = 3 then [n, n - 1, 1] else [n, n - 1, 1, n - 2, 2]).map
    (fun label => slot hn (label - 1))

def Reachable : Prop :=
  let lower := cyclicNet hn (n - 1)
  let top := slot hn (n - 1)
  ∃ partners : Fin (n - 1) → Fin n,
    (∀ i, (partners i).val < n - 1) ∧
    Function.Injective (fun j : Fin n => (frozenBlock top lower partners j.val).symm top) ∧
    (∀ position : Fin n,
      (lower * frozenBlock top lower partners (n - 1)).symm position = targetArray hn position)

private theorem val_slot {i : ℕ} (hi : i < n) : (slot hn i).val = i := Nat.mod_eq_of_lt hi

private theorem slot_as_point (x : Fin n) : slot hn x.val = x :=
  Fin.ext (val_slot hn x.isLt)

private theorem inverse_target (h3 : 3 ≤ n) (x : Fin n) :
    targetArray hn (targetState hn x) = x := by
  have hv := x.isLt
  have hrev : n - (n - x.val - 1) - 1 = x.val := by omega
  have hxr : n - x.val - 1 < n := by omega
  by_cases hm : n % 4 = 1
  · by_cases h0 : x.val = 0
    · rw [targetState, ite_eq_left ⟨hm, h0⟩, targetArray,
        val_slot hn (by omega : n - 1 - 1 < n),
        ite_eq_left ⟨hm, by omega⟩, ← h0, slot_as_point]
    · by_cases h1 : x.val = 1
      · rw [targetState, ite_eq_right (fun h => h0 h.2), ite_eq_left ⟨hm, h1⟩, targetArray,
          val_slot hn (by omega : n - 1 < n), ite_eq_right (by omega),
          ite_eq_left ⟨hm, rfl⟩, ← h1, slot_as_point]
      · simp [targetState, targetArray, hm, h0, h1, val_slot hn hxr, hrev,
          show n - x.val - 1 ≠ n - 2 by omega, show n - x.val - 1 ≠ n - 1 by omega,
          slot_as_point]
  · simp [targetState, targetArray, hm, val_slot hn hxr, hrev, slot_as_point]

private theorem lower_fixes (h3 : 3 ≤ n) (ho : n % 2 = 1) :
    cyclicNet hn (n - 1) (slot hn (n - 1)) = slot hn (n - 1) := by
  rw [cyclicNet_formula hn _ (by omega) (by omega), ite_eq_right (by omega)]
  apply rotation_fixes hn (by omega)
  rw [val_slot hn (by omega)]

private theorem lower_power (h3 : 3 ≤ n) (ho : n % 2 = 1) :
    cyclicNet hn (n - 1) ^ n = rotation hn (n - 1) := by
  rw [cyclicNet_formula hn _ (by omega) (by omega), ite_eq_right (by omega)]
  have hpow : rotation hn (n - 1) ^ (n - 1) = 1 := by
    unfold rotation
    let f := fun i : Fin (n - 1) => slot hn i.val
    have hinj : Function.Injective f := by
      intro i j hij
      apply Fin.ext
      simpa only [f, val_slot hn (by omega : i.val < n), val_slot hn (by omega : j.val < n)]
        using congrArg Fin.val hij
    simpa only [List.length_ofFn] using
      List.formPerm_pow_length_eq_one_of_nodup _ (List.nodup_ofFn_ofInjective hinj)
  calc
    _ = rotation hn (n - 1) ^ ((n - 1) + 1) := by rw [Nat.sub_add_cancel (by omega)]
    _ = _ := by rw [pow_succ, hpow, one_mul]

private theorem quotient_visit {p q : ℕ} (h3 : 3 ≤ n) (ho : n % 2 = 1)
    (_hp : p < n) (hq : q < n)
    (htarget : (targetState hn (slot hn p)).val =
      if q < n - 1 then (q + 1) % (n - 1) else q) :
    quotient hn (slot hn p) = slot hn q := by
  unfold quotient
  rw [lower_power hn h3 ho]
  apply (rotation hn (n - 1)).injective
  rw [Equiv.apply_symm_apply]
  have he : targetState hn (slot hn p) = slot hn (targetState hn (slot hn p)).val :=
    (slot_as_point hn _).symm
  by_cases hq' : q < n - 1
  · rw [rotation_visit hn (by omega) hq', ite_eq_left hq'] at *
    exact he.trans (congrArg (slot hn) htarget)
  · rw [rotation_fixes hn (by omega) _ (by rw [val_slot hn hq]; omega)]
    simp only [ite_eq_right hq'] at htarget
    exact he.trans (congrArg (slot hn) htarget)

private theorem orbit_arrows_three (h3 : 3 ≤ n) (ho : n % 2 = 1) (hm : n % 4 = 3) :
    quotient hn (slot hn (n - 1)) = slot hn (n - 2) ∧
    quotient hn (slot hn (n - 2)) = slot hn 0 ∧
    quotient hn (slot hn 0) = slot hn (n - 1) := by
  have hmod : n % 4 ≠ 1 := by omega
  refine ⟨quotient_visit hn h3 ho (by omega) (by omega) ?_,
    quotient_visit hn h3 ho (by omega) (by omega) ?_,
    quotient_visit hn h3 ho (by omega) (by omega) ?_⟩
  · simp only [targetState, hmod, false_and, ite_false, val_slot hn (by omega : n - 1 < n)]
    have h : n - (n - 1) - 1 = 0 := by omega
    rw [h, val_slot hn (by omega : 0 < n), ite_eq_left (by omega : n - 2 < n - 1),
      show n - 2 + 1 = n - 1 by omega, Nat.mod_self]
  · simp only [targetState, hmod, false_and, ite_false, val_slot hn (by omega : n - 2 < n)]
    have h : n - (n - 2) - 1 = 1 := by omega
    rw [h, val_slot hn (by omega : 1 < n), ite_eq_left (by omega : 0 < n - 1)]
    exact (Nat.mod_eq_of_lt (by omega : 1 < n - 1)).symm
  · simp [targetState, hmod, val_slot hn (by omega : n - 1 < n), val_slot hn hn]

private theorem orbit_arrows_five (h5 : 5 ≤ n) (ho : n % 2 = 1) (hm : n % 4 = 1) :
    quotient hn (slot hn (n - 1)) = slot hn (n - 2) ∧
    quotient hn (slot hn (n - 2)) = slot hn 0 ∧
    quotient hn (slot hn 0) = slot hn (n - 3) ∧
    quotient hn (slot hn (n - 3)) = slot hn 1 ∧
    quotient hn (slot hn 1) = slot hn (n - 1) := by
  refine ⟨quotient_visit hn (by omega) ho (by omega) (by omega) ?_,
    quotient_visit hn (by omega) ho (by omega) (by omega) ?_,
    quotient_visit hn (by omega) ho (by omega) (by omega) ?_,
    quotient_visit hn (by omega) ho (by omega) (by omega) ?_,
    quotient_visit hn (by omega) ho (by omega) (by omega) ?_⟩
  · simp [targetState, hm, val_slot hn (by omega : n - 1 < n),
      show n - 1 ≠ 0 by omega, show n - 1 ≠ 1 by omega,
      show n - (n - 1) - 1 = 0 by omega, val_slot hn hn,
      show n - 2 < n - 1 by omega, show n - 2 + 1 = n - 1 by omega]
  · simp [targetState, hm, val_slot hn (by omega : n - 2 < n),
      show n - 2 ≠ 0 by omega, show n - 2 ≠ 1 by omega,
      show n - (n - 2) - 1 = 1 by omega, val_slot hn (by omega : 1 < n),
      show 0 < n - 1 by omega, Nat.mod_eq_of_lt (by omega : 1 < n - 1)]
  · simp [targetState, hm, val_slot hn hn, val_slot hn (by omega : n - 1 - 1 < n),
      show n - 3 < n - 1 by omega, show n - 3 + 1 = n - 1 - 1 by omega,
      Nat.mod_eq_of_lt (by omega : n - 1 - 1 < n - 1)]
  · simp [targetState, hm, val_slot hn (by omega : n - 3 < n),
      show n - 3 ≠ 0 by omega, show n - 3 ≠ 1 by omega,
      show n - (n - 3) - 1 = 2 by omega, val_slot hn (by omega : 2 < n),
      show 1 < n - 1 by omega, Nat.mod_eq_of_lt (by omega : 2 < n - 1)]
  · simp [targetState, hm, val_slot hn (by omega : 1 < n), val_slot hn (by omega : n - 1 < n)]

theorem orbit_result (h3 : 3 ≤ n) (ho : n % 2 = 1) :
    (endpointOrbit hn).Nodup ∧
      (endpointOrbit hn).map (quotient hn) = (endpointOrbit hn).drop 1 ++ (endpointOrbit hn).take 1 := by
  by_cases hm : n % 4 = 3
  · obtain ⟨h0, h1, h2⟩ := orbit_arrows_three hn h3 ho hm
    simp only [endpointOrbit, ite_eq_left hm, List.map_cons, List.map_nil, List.drop_succ_cons,
      List.drop_zero, List.take_succ_cons, List.take_zero, show 1 - 1 = 0 by decide,
      show n - 1 - 1 = n - 2 by omega, h0, h1, h2]
    constructor
    · simp [List.nodup_cons, Fin.ext_iff, val_slot hn hn,
        val_slot hn (by omega : n - 1 < n), val_slot hn (by omega : n - 2 < n)]
      omega
    · rfl
  · have hm1 : n % 4 = 1 := by omega
    have h5 : 5 ≤ n := by omega
    obtain ⟨h0, h1, h2, h3', h4⟩ := orbit_arrows_five hn h5 ho hm1
    simp only [endpointOrbit, ite_eq_right hm, List.map_cons, List.map_nil, List.drop_succ_cons,
      List.drop_zero, List.take_succ_cons, List.take_zero, show 1 - 1 = 0 by decide,
      show 2 - 1 = 1 by decide, show n - 1 - 1 = n - 2 by omega,
      show n - 2 - 1 = n - 3 by omega, h0, h1, h2, h3', h4]
    constructor
    · simp [List.nodup_cons, Fin.ext_iff, val_slot hn hn, val_slot hn (by omega : 1 < n),
        val_slot hn (by omega : n - 1 < n), val_slot hn (by omega : n - 2 < n),
        val_slot hn (by omega : n - 3 < n)]
      omega
    · rfl

theorem unreachable_large (h7 : 7 ≤ n) (ho : n % 2 = 1) : ¬ Reachable hn := by
  rintro ⟨partners, _, hinj, hfin⟩
  let C := cyclicNet hn (n - 1)
  let top := slot hn (n - 1)
  let p := fun j => if h : j < n - 1 then partners ⟨j, h⟩ else top
  have hB (j : ℕ) (hj : j ≤ n - 1) :
      frozenBlock top C partners j = block C top p j := by
    apply frozenBlock_eq _ _ _ _ _ _ hj
    intro i
    simp only [p, dite_eq_left i.isLt, Fin.eta]
  have hC : C top = top := lower_fixes hn (by omega) ho
  have high : ∀ a b, a ≤ n - 1 → b ≤ n - 1 →
      (block C top p a).symm top = (block C top p b).symm top → a = b := by
    intro a b ha hb he
    have h := hinj (a₁ := ⟨a, by omega⟩) (a₂ := ⟨b, by omega⟩)
    change (frozenBlock top C partners a).symm top =
      (frozenBlock top C partners b).symm top → _ at h
    rw [hB a ha, hB b hb] at h
    exact congrArg Fin.val (h he)
  let Z := (C ^ ((n - 1) + 1))⁻¹ * (C * block C top p (n - 1))
  have hQ (x : Fin n) : Z x = quotient hn x := by
    have he := hfin (targetState hn x)
    change (C * frozenBlock top C partners (n - 1)).symm (targetState hn x) =
      targetArray hn (targetState hn x) at he
    rw [hB _ le_rfl, inverse_target hn (by omega)] at he
    have hstate : (C * block C top p (n - 1)) x = targetState hn x :=
      (Equiv.symm_apply_eq _).mp he |>.symm
    change (C ^ ((n - 1) + 1))⁻¹ ((C * block C top p (n - 1)) x) = _
    rw [hstate, Nat.sub_add_cancel (by omega : 1 ≤ n)]
    rfl
  by_cases hm : n % 4 = 3
  · obtain ⟨h0, h1, h2⟩ := orbit_arrows_three hn (by omega) ho hm
    have hret : (Z ^ 3) top = top := by
      simp only [show (3 : ℕ) = 2 + 1 by decide, show (2 : ℕ) = 1 + 1 by decide,
        pow_succ', pow_zero, one_apply, mul_apply, hQ, top, h0, h1, h2]
    have h := normalized_no_early_return C top p hC (n - 1) high 3 (by omega) hret
    omega
  · have hm1 : n % 4 = 1 := by omega
    obtain ⟨h0, h1, h2, h3, h4⟩ := orbit_arrows_five hn (by omega) ho hm1
    have hret : (Z ^ 5) top = top := by
      simp only [show (5 : ℕ) = 4 + 1 by decide, show (4 : ℕ) = 3 + 1 by decide,
        show (3 : ℕ) = 2 + 1 by decide, show (2 : ℕ) = 1 + 1 by decide,
        pow_succ', pow_zero, one_apply, mul_apply, hQ, top, h0, h1, h2, h3, h4]
    have h := normalized_no_early_return C top p hC (n - 1) high 5 (by omega) hret
    omega

theorem reachable_three (h : 0 < 3) : Reachable h := by
  change Reachable (by decide : 0 < 3)
  refine ⟨fun _ => 0, by decide +kernel, ?_, by decide +kernel⟩
  unfold Function.Injective
  decide +kernel

theorem reachable_five (h : 0 < 5) : Reachable h := by
  change Reachable (by decide : 0 < 5)
  refine ⟨![0, 2, 1, 1], by decide +kernel, ?_, by decide +kernel⟩
  unfold Function.Injective
  decide +kernel

theorem reachability (h3 : 3 ≤ n) (ho : n % 2 = 1) :
    Reachable hn ↔ n = 3 ∨ n = 5 := by
  constructor
  · intro h
    by_contra! hne
    exact unreachable_large hn (by omega) ho h
  · rintro (rfl | rfl)
    · exact reachable_three _
    · exact reachable_five _

end RussoOdd
