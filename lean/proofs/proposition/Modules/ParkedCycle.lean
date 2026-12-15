import Mathlib.GroupTheory.Perm.Cycle.Concrete
import Mathlib.Data.List.OfFn
import Mathlib.Data.List.FinRange
import Mathlib.Tactic

namespace RussoOdd

open Equiv Equiv.Perm

variable {α : Type*} [DecidableEq α]

def block (C : Perm α) (top : α) (partner : ℕ → α) : ℕ → Perm α
  | 0 => 1
  | j + 1 => swap (partner j) top * C * block C top partner j

def starProduct (top : α) (partner : ℕ → α) : ℕ → Perm α
  | 0 => 1
  | j + 1 => swap (partner j) top * starProduct top partner j

omit [DecidableEq α] in
theorem perm_pow_fixes (C : Perm α) (top : α) (hC : C top = top) (j : ℕ) :
    (C ^ j) top = top := by
  induction j with
  | zero => rfl
  | succ j ih => rw [pow_succ', mul_apply, ih, hC]

private theorem conjugation_of_swap (p : Perm α) (a b : α) :
    swap a b * p = p * swap (p.symm a) (p.symm b) := by
  apply Equiv.ext
  intro x
  simp only [mul_apply]
  by_cases ha : x = p.symm a
  · subst x
    simp
  by_cases hb : x = p.symm b
  · subst x
    simp
  rw [swap_apply_of_ne_of_ne ha hb, swap_apply_of_ne_of_ne]
  · exact fun h => ha (p.injective (h.trans (p.apply_symm_apply a).symm))
  · exact fun h => hb (p.injective (h.trans (p.apply_symm_apply b).symm))

def rotatedPartner (C : Perm α) (partner : ℕ → α) (j : ℕ) : α :=
  (C ^ (j + 1)).symm (partner j)

theorem block_normalized (C : Perm α) (top : α) (partner : ℕ → α) (hC : C top = top)
    (j : ℕ) :
    block C top partner j = C ^ j * starProduct top (rotatedPartner C partner) j := by
  induction j with
  | zero => simp [block, starProduct]
  | succ j ih =>
    have hfix : (C ^ (j + 1)).symm top = top :=
      (Equiv.symm_apply_eq (C ^ (j + 1))).mpr (perm_pow_fixes C top hC _).symm
    rw [block, ih, mul_assoc, ← mul_assoc C, ← pow_succ', ← mul_assoc, conjugation_of_swap,
      hfix, mul_assoc]
    rfl

theorem parked_normalized (C : Perm α) (top : α) (partner : ℕ → α) (hC : C top = top)
    (j : ℕ) :
    (block C top partner j).symm top = (starProduct top (rotatedPartner C partner) j).symm top := by
  rw [block_normalized C top partner hC j]
  change (starProduct top (rotatedPartner C partner) j).symm ((C ^ j).symm top) = _
  rw [(Equiv.symm_apply_eq (C ^ j)).mpr (perm_pow_fixes C top hC j).symm]

def orbitList (e : ℕ → α) (j : ℕ) : List α :=
  List.ofFn (fun i : Fin (j + 1) => e i.val)

omit [DecidableEq α] in
theorem orbitList_succ (e : ℕ → α) (j : ℕ) :
    orbitList e (j + 1) = orbitList e j ++ [e (j + 1)] := by
  rw [orbitList, List.ofFn_succ']
  simp only [List.concat_eq_append, Fin.val_castSucc, Fin.val_last, orbitList]

omit [DecidableEq α] in
theorem orbitList_starts (e : ℕ → α) (j : ℕ) :
    ∃ tail, orbitList e j = e 0 :: tail := by
  rw [orbitList, List.ofFn_succ]
  exact ⟨_, rfl⟩

omit [DecidableEq α] in
theorem orbitList_nodup {e : ℕ → α} {j : ℕ}
    (he : ∀ a b, a ≤ j → b ≤ j → e a = e b → a = b) : (orbitList e j).Nodup := by
  rw [orbitList, List.nodup_ofFn]
  intro a b h
  exact Fin.ext (he _ _ (Nat.le_of_lt_succ a.isLt) (Nat.le_of_lt_succ b.isLt) h)

theorem formPerm_append_fresh {top next : α} {tail : List α}
    (h : (top :: tail ++ [next]).Nodup) :
    (top :: tail ++ [next]).formPerm = swap next top * (top :: tail).formPerm := by
  rw [List.formPerm_eq_of_isRotated h (List.isRotated_concat next (top :: tail)),
    List.formPerm_cons_cons]

theorem starProduct_formPerm (top : α) (partner : ℕ → α) (n : ℕ)
    (he : ∀ a b, a ≤ n → b ≤ n →
      (starProduct top partner a).symm top = (starProduct top partner b).symm top → a = b) :
    starProduct top partner n =
      (orbitList (fun j => (starProduct top partner j).symm top) n).formPerm := by
  induction n with
  | zero => simp [starProduct, orbitList, List.ofFn_succ]
  | succ n ih =>
    let e : ℕ → α := fun j => (starProduct top partner j).symm top
    have hzero : e 0 = top := rfl
    have hprev := ih (fun a b ha hb => he a b (by omega) (by omega))
    have hnew : e (n + 1) ∉ orbitList e n := by
      simp only [orbitList, List.mem_ofFn]
      rintro ⟨i, hi⟩
      have := he i.val (n + 1) (by omega) (by omega) hi
      omega
    have heval : starProduct top partner n (e (n + 1)) = e (n + 1) := by
      rw [hprev]
      exact List.formPerm_apply_of_notMem hnew
    have hpartner : partner n = e (n + 1) := by
      have hh : starProduct top partner (n + 1) (e (n + 1)) = top :=
        (starProduct top partner (n + 1)).apply_symm_apply _
      rw [starProduct, mul_apply, heval] at hh
      exact ((swap (partner n) top).injective (by simpa using hh)).symm
    change starProduct top partner (n + 1) = (orbitList e (n + 1)).formPerm
    have hnodup := orbitList_nodup (e := e) he
    obtain ⟨tail, htail⟩ := orbitList_starts e n
    rw [hzero] at htail
    rw [orbitList_succ, htail] at hnodup
    rw [starProduct, hpartner, hprev, orbitList_succ, htail]
    exact (formPerm_append_fresh hnodup).symm

theorem starProduct_of_order (e : ℕ → α) (n : ℕ)
    (he : ∀ a b, a ≤ n → b ≤ n → e a = e b → a = b) :
    starProduct (e 0) (fun j => e (j + 1)) n = (orbitList e n).formPerm := by
  induction n with
  | zero => simp [starProduct, orbitList, List.ofFn_succ]
  | succ n ih =>
    have hprev := ih (fun a b ha hb => he a b (by omega) (by omega))
    have hn := orbitList_nodup he
    obtain ⟨tail, htail⟩ := orbitList_starts e n
    rw [orbitList_succ, htail] at hn
    rw [starProduct, hprev, orbitList_succ, htail]
    exact (formPerm_append_fresh hn).symm

theorem normalized_no_early_return (C : Perm α) (top : α) (partner : ℕ → α) (hC : C top = top)
    (n : ℕ)
    (hpark : ∀ a b, a ≤ n → b ≤ n →
      (block C top partner a).symm top = (block C top partner b).symm top → a = b)
    (j : ℕ) (hj : j ≤ n)
    (hreturn : (((C ^ (n + 1))⁻¹ * (C * block C top partner n)) ^ j) top = top) :
    j = 0 := by
  let p := rotatedPartner C partner
  let e : ℕ → α := fun i => (starProduct top p i).symm top
  have hinj : ∀ a b, a ≤ n → b ≤ n → e a = e b → a = b := by
    intro a b ha hb he
    apply hpark a b ha hb
    rw [parked_normalized C top partner hC a, parked_normalized C top partner hC b]
    exact he
  rw [block_normalized C top partner hC, ← mul_assoc C, ← pow_succ', ← mul_assoc,
    inv_mul_cancel, one_mul] at hreturn
  rw [starProduct_formPerm top p n hinj] at hreturn
  have he : e 0 = top := rfl
  have hpow := List.formPerm_pow_apply_getElem (orbitList e n) (orbitList_nodup hinj)
    j 0 (by simp [orbitList])
  change ((orbitList e n).formPerm ^ j) top = top at hreturn
  have hstep : ((orbitList e n).formPerm ^ j) top = e j := by
    simpa only [orbitList, List.getElem_ofFn, Fin.val_mk, List.length_ofFn, Nat.zero_add,
      Nat.mod_eq_of_lt (Nat.lt_succ_of_le hj), he] using hpow
  have hj' := hreturn.symm.trans hstep
  exact hinj j 0 hj (Nat.zero_le _) (hj'.symm.trans he.symm)

end RussoOdd
