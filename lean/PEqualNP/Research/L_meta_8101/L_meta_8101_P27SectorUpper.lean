import PEqualNP.Research.L_meta_8101.L_meta_8101_P27EdgeEnergy
import PEqualNP.Research.L_meta_8101.L_meta_8101_P10ProfileCounts
import PEqualNP.Research.L_meta_8101.L_meta_8101_P21ActualRows
namespace Cached8101.Cross.SectorEnergy
open SixCore (core)
attribute [local irreducible] core near vertices paired
set_option maxHeartbeats 1500000

def cost (n : ℕ) := if n = 0 then 105 else if n = 1 then 30 else 9

private theorem wmono {a b : ℕ} (h : a ≤ b) : w a ≤ w b :=
  Nat.mul_le_mul h (min_le_min_right 5 h)

theorem labelWeight {K f c} (R : ProfileRoute K f c) (ho : ∀ v, Owns K.A K.B v (f v)) (s) :
    w (sector K c s).card ≤ cost (R.n s) := by
  classical
  have asLoc : R.toPacking.group s ⊆ localizedTags K f c s := by
    intro p pg
    obtain ⟨pt,ps⟩ := Finset.mem_filter.mp pg
    have sec : p ∈ sector K c s := Finset.mem_inter.mpr ⟨ps ▸ R.holds p pt,(Finset.mem_filter.mp pt).1⟩
    refine localizedMem.mpr ⟨pt,sec,R.toPacking.mate p,R.same p pt,?_⟩
    intro q hq
    obtain ⟨ne,qm⟩ := Finset.mem_erase.mp hq
    exact R.localize p pt q (ps.symm ▸ qm) ne
  by_cases z : R.n s = 0
  · have small : (sector K c s).card ≤ 21 :=
      (Finset.card_le_card Finset.inter_subset_right).trans_eq ((by decide : ∀ c,(sameColor c).card = 21) c)
    simpa [z,cost] using (wmono small).trans_eq (by decide : w 21 = 105)
  by_cases one : R.n s = 1
  · obtain ⟨p,pm⟩ := Finset.card_pos.mp (show 0 < (R.toPacking.group s).card by change 0<R.n s;omega)
    obtain ⟨_,ps,m,_,loc⟩ := localizedMem.mp (asLoc pm)
    have b := (Finset.card_le_card (show (sector K c s).erase p ⊆ near m from fun q qm => loc q qm)).trans_eq (nearFive m)
    have e := Finset.card_erase_add_one ps
    have small : (sector K c s).card ≤ 6 := by omega
    simpa [one,cost] using (wmono small).trans_eq (by decide : w 6 = 30)
  · have two : 2 ≤ (localizedTags K f c s).card := (show 2 ≤ (R.toPacking.group s).card by change 2 ≤ R.n s; omega).trans (Finset.card_le_card asLoc)
    simpa [cost,z,one] using (wmono (twoTagsBoundSector K ho two)).trans_eq (by decide : w 3 = 9)

theorem outside {K f c s} (ho : ∀ u, Owns K.A K.B u (f u)) (pref : PrefersSingles K.A K.B f)
    (hs : s ∉ labelsAll K f c) :
    w (sector K c s).card ≤ (if s ∈ ownerSides f c then 1 else 0) := by
  classical
  have only (u) (um : u ∈ sector K c s) : f u = s := by
    by_contra ne
    exact hs (backupSignDestination K ho pref (mem_sameColor.mp (Finset.mem_inter.mp um).2) (Finset.mem_inter.mp um).1 (Ne.symm ne))
  by_cases own : s ∈ ownerSides f c
  · have one : (sector K c s).card ≤ 1 := Finset.card_le_one.mpr (fun u um v vm =>
      sameOwnerInjective ho ((mem_sameColor.mp (Finset.mem_inter.mp um).2).trans (mem_sameColor.mp (Finset.mem_inter.mp vm).2).symm) ((only u um).trans (only v vm).symm))
    simpa [own] using (wmono one).trans_eq (by decide : w 1 = 1)
  · have empty : sector K c s = ∅ := Finset.eq_empty_iff_forall_notMem.mpr (fun u um =>
      own (Finset.mem_image.mpr ⟨u,(Finset.mem_inter.mp um).2,only u um⟩))
    simp [empty,own,w]

theorem upper {K f c} (R : ProfileRoute K f c) (ho : ∀ v, Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f) :
    shoreWeight K c ≤ 21 + ∑s∈labelsAll K f c, cost (R.n s) := by
  classical
  let J := labelsAll K f c
  let O := ownerSides f c
  have each (s : OperandId 20) : w (sector K c s).card ≤
      (if s ∈ O then 1 else 0) + (if s ∈ J then cost (R.n s) else 0) := by
    by_cases sm : s ∈ J
    · rw [if_pos sm]; exact (labelWeight R ho s).trans (Nat.le_add_left _ _)
    · rw [if_neg sm,Nat.add_zero]; exact outside ho pref sm
  have h := Finset.sum_le_sum (s := (Finset.univ : Finset (OperandId 20))) (fun s _ => each s)
  have ind (U : Finset (OperandId 20)) (F : OperandId 20 → ℕ) :
      (∑s, if s ∈ U then F s else 0) = ∑s∈U,F s := by
    rw [←Finset.sum_filter]; simp
  rw [Finset.sum_add_distrib,ind O (fun _ => 1),ind J,Finset.sum_const,smul_eq_mul,Nat.mul_one] at h
  change shoreWeight K c ≤ (ownerSides f c).card + ∑s∈J,cost (R.n s) at h
  simpa only [ownerCount ho] using h

theorem labelCount {K f c} (ho : ∀ v, Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f) :
    (labelsAll K f c).card ≤ ((paired f).card - 2 - (pureSigns K f (!c)).card) +
      ((core K.A K.B (!c)).card - (paired f).card) := by
  have un : (unusedSigns f).card + 2 = (paired f).card := sharedUnusedCount ho
  have inc : pureSigns K f (!c) ⊆ unusedSigns f := Finset.filter_subset _ _
  have e : (freeFor K f c).card + (pureSigns K f (!c)).card = (unusedSigns f).card :=
    Finset.card_sdiff_add_card_eq_card inc
  have extra := BlockBudget.Front21.extraSize (c:=c) ho pref
  have h : (labelsAll K f c).card ≤ (freeFor K f c).card + (unpairedCoreSigns K f c).card :=
    Finset.card_union_le _ _
  omega
end Cached8101.Cross.SectorEnergy
#print axioms Cached8101.Cross.SectorEnergy.upper
#print axioms Cached8101.Cross.SectorEnergy.labelCount
