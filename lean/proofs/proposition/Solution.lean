-- trureturing-ref: d641cfeb294e9f3061ed2a0936b3f8f201c4b063
import Target
import D5.S3.Combinatorics.Permutation.SemiBaxter.Equinumerosity

open D5.S3.Combinatorics.Permutation.SemiBaxter
open D5.S3.Combinatorics.Permutation.SemiBaxter.Insertion
open D5.S3.Combinatorics.Permutation.SemiBaxter.AdjacentSwap

private theorem avoids1423_iff {n : ℕ} (π : Equiv.Perm (Fin n)) :
    (¬ containsVincular1423 π) ↔ Avoids1423 π := by
  unfold containsVincular1423 Avoids1423 Insertion.Contains1423 Insertion.Occurrence
  apply not_congr
  constructor
  · rintro ⟨a, b, c, d, _, hbc, hcd, hadj, hac, hcdVal, hdb⟩
    exact ⟨a, b, c, d, hadj.symm, hbc, hcd, hac, hcdVal, hdb⟩
  · rintro ⟨a, b, c, d, hadj, hbc, hcd, hac, hcdVal, hdb⟩
    have hab : a < b := by
      change a.val < b.val
      omega
    exact ⟨a, b, c, d, hab, hbc, hcd, hadj.symm, hac, hcdVal, hdb⟩

private def permutationWord {n : ℕ} (π : Equiv.Perm (Fin n)) : List ℕ :=
  List.ofFn fun i => (π i).val + 1

private theorem permutationWord_length {n : ℕ} (π : Equiv.Perm (Fin n)) :
    (permutationWord π).length = n :=
  List.length_ofFn

private theorem permutationWord_getElem {n : ℕ} (π : Equiv.Perm (Fin n)) {i : ℕ}
    (hi : i < (permutationWord π).length) :
    (permutationWord π)[i]'hi =
      (π ⟨i, by simpa only [permutationWord_length] using hi⟩).val + 1 :=
  List.getElem_ofFn hi

private theorem permutationWord_getD {n : ℕ} (π : Equiv.Perm (Fin n)) (i : Fin n) :
    (permutationWord π).getD i.val 0 = (π i).val + 1 := by
  rcases i with ⟨i, hi⟩
  rw [List.getD_eq_getElem?_getD, permutationWord, List.getElem?_ofFn, dite_eq_left hi,
    Option.getD_some]

private theorem permutationWord_perm {n : ℕ} (π : Equiv.Perm (Fin n)) :
    (permutationWord π).Perm (List.range' 1 n) := by
  have hnodup : (permutationWord π).Nodup := by
    rw [permutationWord, List.nodup_iff_pairwise_ne, List.pairwise_ofFn]
    intro i j hij heq
    exact (ne_of_lt hij) (π.injective (Fin.ext (Nat.add_right_cancel heq)))
  apply (List.perm_ext_iff_of_nodup hnodup List.nodup_range').mpr
  intro value
  simp only [permutationWord, List.mem_ofFn, List.mem_range', Nat.one_mul]
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨(π i).val, (π i).isLt, Nat.add_comm _ _⟩
  · rintro ⟨i, hi, rfl⟩
    refine ⟨π.symm ⟨i, hi⟩, ?_⟩
    simp [Nat.add_comm]

private noncomputable def permutationWordEquiv (n : ℕ) :
    Equiv.Perm (Fin n) ≃ {p : List ℕ // p.Perm (List.range' 1 n)} := by
  refine Equiv.ofBijective (fun π => ⟨permutationWord π, permutationWord_perm π⟩) ⟨?_, ?_⟩
  · intro π σ heq
    have hvalues := List.ofFn_inj.mp (congrArg Subtype.val heq)
    apply Equiv.ext
    intro i
    exact Fin.ext (Nat.add_right_cancel (congrFun hvalues i))
  · intro p
    have hlength : p.val.length = n := p.property.length_eq.trans List.length_range'
    have hnodup := p.property.nodup_iff.mpr List.nodup_range'
    have hvalues (i : ℕ) (hi : i < p.val.length) :
        1 ≤ p.val[i]'hi ∧ p.val[i]'hi ≤ n := by
      have hmem := p.property.mem_iff.mp (List.getElem_mem (l := p.val) hi)
      obtain ⟨j, hj, hvalue⟩ := List.mem_range'.mp hmem
      simp only [Nat.one_mul] at hvalue
      omega
    let toValue (i : Fin n) : Fin n :=
      ⟨p.val[i.val]'(hlength.symm ▸ i.isLt) - 1, by
        have h := hvalues i.val (hlength.symm ▸ i.isLt)
        omega⟩
    have hvalue (i : Fin n) :
        (toValue i).val + 1 = p.val[i.val]'(hlength.symm ▸ i.isLt) := by
      have h := hvalues i.val (hlength.symm ▸ i.isLt)
      dsimp [toValue]
      omega
    have hinj : Function.Injective toValue := by
      intro i j heq
      apply Fin.ext
      apply hnodup.eq_of_getElem_eq (hlength.symm ▸ i.isLt) (hlength.symm ▸ j.isLt)
      calc
        _ = (toValue i).val + 1 := (hvalue i).symm
        _ = (toValue j).val + 1 := congrArg (fun x : Fin n => x.val + 1) heq
        _ = _ := hvalue j
    let π := Equiv.ofBijective toValue ⟨hinj, Finite.surjective_of_injective hinj⟩
    refine ⟨π, Subtype.ext ?_⟩
    change permutationWord π = p.val
    apply List.ext_getElem ((permutationWord_length π).trans hlength.symm)
    intro i hi hp
    rw [permutationWord_getElem π hi]
    exact hvalue ⟨i, hlength ▸ hp⟩

private theorem contains2143_word_iff {n : ℕ} (π : Equiv.Perm (Fin n)) :
    containsVincular2143 π ↔ ContainsV2143 (permutationWord π) := by
  unfold containsVincular2143 ContainsV2143
  constructor
  · rintro ⟨a, b, c, d, hab, _, hcd, hadj, hba, had, hdc⟩
    simp only [Fin.lt_def] at hab hcd hba had hdc
    refine ⟨a.val, b.val, d.val, hab, ?_, ?_, ?_⟩
    · simpa only [← hadj] using hcd
    · simpa only [permutationWord_length] using d.isLt
    · rw [← hadj, permutationWord_getD π a, permutationWord_getD π b,
        permutationWord_getD π c, permutationWord_getD π d]
      exact ⟨Nat.add_lt_add_right hba 1, Nat.add_lt_add_right had 1,
        Nat.add_lt_add_right hdc 1⟩
  · rintro ⟨i, j, k, hij, hjk, hk, hji, hik, hkj⟩
    rw [permutationWord_length] at hk
    have hi : i < n := by omega
    have hj : j < n := by omega
    have hjNext : j + 1 < n := by omega
    rw [permutationWord_getD π ⟨j, hj⟩, permutationWord_getD π ⟨i, hi⟩] at hji
    rw [permutationWord_getD π ⟨i, hi⟩, permutationWord_getD π ⟨k, hk⟩] at hik
    rw [permutationWord_getD π ⟨k, hk⟩, permutationWord_getD π ⟨j + 1, hjNext⟩] at hkj
    exact ⟨⟨i, hi⟩, ⟨j, hj⟩, ⟨j + 1, hjNext⟩, ⟨k, hk⟩,
      hij, Nat.lt_succ_self j, hjk, rfl, Nat.lt_of_add_lt_add_right hji,
      Nat.lt_of_add_lt_add_right hik, Nat.lt_of_add_lt_add_right hkj⟩

private noncomputable def avoider2143Equiv (n : ℕ) :
    {π : Equiv.Perm (Fin n) // ¬ containsVincular2143 π} ≃ ↥(avoiding ContainsV2143 n) :=
  ((permutationWordEquiv n).subtypeEquiv
    (q := fun p => ¬ ContainsV2143 p.val) (fun π => not_congr (contains2143_word_iff π))).trans
    (Equiv.subtypeSubtypeEquivSubtypeInter
      (fun p : List ℕ => p.Perm (List.range' 1 n)) (fun p => ¬ ContainsV2143 p))

theorem wishpool_solution : wishpool_target_prop := by
  intro n
  calc
    _ = (avoiding Literal1423 n).ncard :=
      (Nat.card_congr ((Equiv.subtypeEquivRight avoids1423_iff).trans
        (literalAvoiderEquiv n))).trans (Nat.card_coe_set_eq _)
    _ = (avoiding ContainsV2143 n).ncard := Equinumerosity.result n
    _ = _ := ((Nat.card_congr (avoider2143Equiv n)).trans (Nat.card_coe_set_eq _)).symm
