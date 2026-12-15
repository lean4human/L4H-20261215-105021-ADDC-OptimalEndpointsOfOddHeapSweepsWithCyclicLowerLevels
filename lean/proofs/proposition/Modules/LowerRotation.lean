import ParkedCycle
import Mathlib

namespace RussoOdd

open Equiv Equiv.Perm

variable {n : ℕ} (hn : 0 < n)

def slot (i : ℕ) : Fin n := ⟨i % n, Nat.mod_lt _ hn⟩

omit hn in
def cyclicPartner (level round : ℕ) : ℕ :=
  if level = 2 ∨ level % 2 = 1 then 1
  else if round = 1 then level - 1
  else if round = level - 1 then 1
  else round

def physicalPartner (level j : ℕ) : Fin n :=
  slot hn (cyclicPartner level (j + 1) - 1)

def frozenBlock {rounds : ℕ} (top : Fin n) (lower : Perm (Fin n)) (partners : Fin rounds → Fin n)
    (j : ℕ) : Perm (Fin n) :=
  ((List.finRange rounds).take j).foldl
    (fun start round => Equiv.swap (partners round) top * lower * start) 1

theorem frozenBlock_eq {rounds : ℕ} (top : Fin n) (lower : Perm (Fin n))
    (partners : Fin rounds → Fin n) (p : ℕ → Fin n)
    (hp : ∀ i : Fin rounds, partners i = p i.val) (j : ℕ) (hj : j ≤ rounds) :
    frozenBlock top lower partners j = block lower top p j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    have hjr : j < rounds := by omega
    have hlen : j < (List.finRange rounds).length := by simpa
    rw [frozenBlock, List.take_add_one, List.getElem?_eq_getElem hlen, Option.toList_some,
      List.foldl_concat, block]
    rw [← frozenBlock, ih (by omega), hp]
    congr 3
    simp

def cyclicNet : ℕ → Perm (Fin n)
  | 0 => 1
  | rounds + 1 =>
      let lower := cyclicNet rounds
      let top := slot hn rounds
      let partners : Fin rounds → Fin n := fun i => physicalPartner hn (rounds + 1) i.val
      lower * frozenBlock top lower partners rounds

private theorem slot_val {i : ℕ} (hi : i < n) : (slot hn i).val = i := Nat.mod_eq_of_lt hi

private theorem slot_inj {i j : ℕ} (hi : i < n) (hj : j < n) (h : slot hn i = slot hn j) :
    i = j := by
  simpa only [slot_val hn hi, slot_val hn hj] using congrArg Fin.val h

def rotation (count : ℕ) : Perm (Fin n) :=
  (List.ofFn (fun i : Fin count => slot hn i.val)).formPerm

private theorem rotation_nodup {count : ℕ} (hc : count ≤ n) :
    (List.ofFn (fun i : Fin count => slot hn i.val)).Nodup :=
  List.nodup_ofFn_ofInjective fun i j h =>
    Fin.ext (slot_inj hn (i.isLt.trans_le hc) (j.isLt.trans_le hc) h)

theorem rotation_visit {count i : ℕ} (hc : count ≤ n) (hi : i < count) :
    rotation hn count (slot hn i) = slot hn ((i + 1) % count) := by
  have hp := List.formPerm_apply_getElem _ (rotation_nodup hn hc) i
    (by simpa using hi)
  simpa only [rotation, List.length_ofFn, List.getElem_ofFn, Fin.val_mk] using hp

theorem rotation_fixes {count : ℕ} (hc : count ≤ n) (x : Fin n) (hx : count ≤ x.val) :
    rotation hn count x = x := by
  apply List.formPerm_apply_of_notMem
  simp only [List.mem_ofFn]
  rintro ⟨i, hi⟩
  have hval := congrArg Fin.val hi
  rw [slot_val hn (i.isLt.trans_le hc)] at hval
  omega

private theorem rotated_path (k : ℕ) (hk : k < n) :
    (orbitList (fun j => slot hn (if j = 0 then k else j - 1)) k).formPerm =
      rotation hn (k + 1) := by
  let entries := List.ofFn (fun i : Fin k => slot hn i.val)
  have horb : orbitList (fun j => slot hn (if j = 0 then k else j - 1)) k =
      slot hn k :: entries := by
    rw [orbitList, List.ofFn_succ]
    simp [entries]
  have hlist : List.ofFn (fun i : Fin (k + 1) => slot hn i.val) = entries ++ [slot hn k] := by
    rw [List.ofFn_succ']
    simp only [List.concat_eq_append, Fin.val_castSucc, Fin.val_last, entries]
  have hnd := rotation_nodup hn (show k + 1 ≤ n by omega)
  rw [hlist] at hnd
  rw [horb, rotation, hlist]
  exact (List.formPerm_eq_of_isRotated hnd (List.isRotated_concat _ _)).symm

private theorem block_constant (C : Perm (Fin n)) (top partner : Fin n) (j : ℕ) :
    block C top (fun _ => partner) j = (swap partner top * C) ^ j := by
  induction j with
  | zero => rfl
  | succ j ih => rw [block, ih, pow_succ']

private theorem cycle_step_odd {k : ℕ} (hk : k < n) (hko : k % 2 = 0) (hkpos : 0 < k) :
    rotation hn k * block (rotation hn k) (slot hn k)
      (physicalPartner hn (k + 1)) k = swap (slot hn 0) (slot hn k) := by
  let C := rotation hn k
  let D := swap (slot hn 0) (slot hn k)
  have hpart : physicalPartner hn (k + 1) = fun _ => slot hn 0 := by
    funext j
    have hm : (k + 1) % 2 = 1 := by omega
    simp [physicalPartner, cyclicPartner, hm]
  have hstep : D * C = rotation hn (k + 1) := by
    apply Equiv.ext
    intro x
    have hxe : slot hn x.val = x := Fin.ext (slot_val hn x.isLt)
    rw [← hxe]
    have hkn : k + 1 ≤ n := by omega
    simp only [D, C, mul_apply]
    by_cases hlt : x.val < k
    · rw [rotation_visit hn hk.le hlt, rotation_visit hn hkn (by omega : x.val < k + 1)]
      by_cases hlast : x.val + 1 = k
      · rw [hlast, Nat.mod_self, Nat.mod_eq_of_lt (by omega : k < k + 1), swap_apply_left]
      · have hsmall : x.val + 1 < k := by omega
        rw [Nat.mod_eq_of_lt hsmall, Nat.mod_eq_of_lt (by omega : x.val + 1 < k + 1)]
        apply swap_apply_of_ne_of_ne <;> intro he
        · exact Nat.succ_ne_zero x.val (slot_inj hn (by omega) (by omega) he)
        · exact hlast (slot_inj hn (by omega) hk he)
    · rw [rotation_fixes hn hk.le _ (by rw [slot_val hn x.isLt]; omega)]
      by_cases he : x.val = k
      · rw [he, rotation_visit hn hkn (by omega : k < k + 1), Nat.mod_self, swap_apply_right]
      · rw [rotation_fixes hn hkn _ (by rw [slot_val hn x.isLt]; omega)]
        apply swap_apply_of_ne_of_ne <;> intro h
        · exact (by omega : x.val ≠ 0) (slot_inj hn x.isLt (by omega) h)
        · exact he (slot_inj hn x.isLt hk h)
  have hpower : (D * C) ^ (k + 1) = 1 := by
    rw [hstep, rotation]
    simpa using List.formPerm_pow_length_eq_one_of_nodup _
      (rotation_nodup hn (show k + 1 ≤ n by omega))
  rw [hpart, block_constant]
  change C * (D * C) ^ k = D
  have hDC : D * (C * (D * C) ^ k) = 1 := by rwa [← mul_assoc, ← pow_succ']
  have hD : D * D = 1 := by dsimp [D]; exact swap_mul_self _ _
  exact mul_left_cancel (hDC.trans hD.symm)

private theorem cycle_step_even {k : ℕ} (hk : k < n) (hko : k % 2 = 1) :
    swap (slot hn 0) (slot hn (k - 1)) *
      block (swap (slot hn 0) (slot hn (k - 1))) (slot hn k)
        (physicalPartner hn (k + 1)) k = rotation hn (k + 1) := by
  let C := swap (slot hn 0) (slot hn (k - 1))
  let top := slot hn k
  let path := fun j => slot hn (if j = 0 then k else j - 1)
  have hC : C top = top := by
    dsimp [C, top]
    apply swap_apply_of_ne_of_ne <;> intro he
    · exact (by omega : k ≠ 0) (slot_inj hn hk (by omega) he)
    · exact (by omega : k ≠ k - 1) (slot_inj hn hk (by omega) he)
  have hCsq : C ^ 2 = 1 := by rw [pow_two]; exact swap_mul_self _ _
  have hCpow (j : ℕ) : C ^ j = C ^ (j % 2) := by
    conv_lhs => rw [← Nat.mod_add_div j 2, pow_add, pow_mul, hCsq, one_pow, mul_one]
  have hagree (j : ℕ) (hj : j < k) :
      physicalPartner hn (k + 1) j = (C ^ (j + 1)) (slot hn j) := by
    rw [hCpow]
    by_cases hzero : j = 0
    · subst j
      have hk1 : k + 1 = 2 ∨ k + 1 ≠ 2 := em _
      rcases hk1 with hs | hs
      · have : k = 1 := by omega
        subst k
        simp [physicalPartner, cyclicPartner, C]
      · simp [physicalPartner, cyclicPartner, hs, show (k + 1) % 2 = 0 by omega,
          C, swap_apply_left]
    · by_cases hlast : j = k - 1
      · subst j
        have hlarge : k + 1 ≠ 2 := by omega
        simp [physicalPartner, cyclicPartner, hlarge, show (k + 1) % 2 = 0 by omega,
          show k ≠ 1 by omega, show k - 1 + 1 = k + 1 - 1 by omega,
          hko, C, swap_apply_right]
      · have hlarge : k + 1 ≠ 2 := by omega
        have hmid : C (slot hn j) = slot hn j := by
          apply swap_apply_of_ne_of_ne <;> intro h
          · exact hzero (slot_inj hn (by omega) (by omega) h)
          · exact hlast (slot_inj hn (by omega) (by omega) h)
        rw [perm_pow_fixes C (slot hn j) hmid]
        simp [physicalPartner, cyclicPartner, hlarge, show (k + 1) % 2 = 0 by omega,
          hzero, show j + 1 ≠ k by omega]
  have hr (j : ℕ) (hj : j < k) :
      rotatedPartner C (physicalPartner hn (k + 1)) j = path (j + 1) := by
    rw [rotatedPartner, hagree j hj, Equiv.symm_apply_apply]
    simp [path]
  have hargs (j : ℕ) (hj : j ≤ k) :
      starProduct top (rotatedPartner C (physicalPartner hn (k + 1))) j =
        starProduct (path 0) (fun i => path (i + 1)) j := by
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [starProduct, starProduct, hr j (by omega), ih (by omega)]
      rfl
  have hinj (a b : ℕ) (ha : a ≤ k) (hb : b ≤ k) (he : path a = path b) : a = b := by
    unfold path at he
    have hval := slot_inj hn (by split <;> omega) (by split <;> omega) he
    split_ifs at hval <;> omega
  change C * block C top (physicalPartner hn (k + 1)) k = _
  rw [block_normalized C top _ hC, ← mul_assoc, ← pow_succ', hCpow, show (k+1) % 2 = 0 by omega,
    pow_zero, one_mul, hargs k le_rfl, starProduct_of_order path k hinj]
  exact rotated_path hn k hk

theorem cyclicNet_formula (k : ℕ) (hk : 0 < k) (hkn : k ≤ n) :
    cyclicNet hn k = if k % 2 = 1 then swap (slot hn 0) (slot hn (k - 1)) else rotation hn k := by
  induction k with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero => simp [cyclicNet, frozenBlock, Equiv.Perm.one_def]
    | succ k =>
      have hi := ih (by omega) (by omega)
      rw [cyclicNet, frozenBlock_eq _ _ _ (physicalPartner hn (k + 2)) (fun _ => rfl) _ le_rfl, hi]
      by_cases hm : (k + 1) % 2 = 0
      · rw [ite_eq_right (by omega : ¬ (k + 1) % 2 = 1), ite_eq_left (by omega : (k + 1 + 1) % 2 = 1)]
        exact cycle_step_odd hn (by omega) hm (by omega)
      · rw [ite_eq_left (by omega : (k + 1) % 2 = 1), ite_eq_right (by omega : ¬ (k + 1 + 1) % 2 = 1)]
        exact cycle_step_even hn (by omega) (by omega)

end RussoOdd
