import PEqualNP.Research.L_meta_8101.L_meta_8101_FiveSharedAsymmetricBoundary
namespace Cached8101.Split
open SixCore (core coreMem taggedInCore)
def Omissions (K : Candidate) (f : V → OperandId 20) (c : Bool) : Prop :=
  ∀ p ∈ core K.A K.B c, ∃ X ⊆ core K.A K.B (!c) \ tagged f (!c), X.card ≤ 2 ∧
    (∀ w ∈ X, p ∈ vertices K.A K.B (f w)) ∧
    ∀ q ∈ (core K.A K.B c).erase p,
      (∀ y ∈ vertices K.A K.B (f p), color y = !c → plane.Adj q y) ∨
      ∃ w ∈ X, q ∈ near w ∧ q ∉ vertices K.A K.B (f w)

theorem singletonFreeOfTwelve (K : Candidate) {f : V → OperandId 20}
    (ho : ∀ v, Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f)
    (five : (paired f).card = 5) (c : Bool) (large : 12 ≤ (core K.A K.B (!c)).card) :
    ∃ j, freeFor K f c = {j} := by
  have two : 2 ≤ (pureSigns K f (!c)).card := by
    by_contra! tiny
    have pos := Finset.card_pos.mpr (pureNonempty K ho pref five (!c))
    obtain ⟨j,single⟩ := Finset.card_eq_one.mp (show (pureSigns K f (!c)).card = 1 by omega)
    have count := (taggedCount ho (!c)).trans five
    have le := uniquePureEleven K ho pref single (by omega)
    omega
  have total : (unusedSigns f).card + 2 = (paired f).card := sharedUnusedCount ho
  have parts := freePartition K f c
  obtain ⟨j,jp⟩ := pureNonempty K ho pref five c
  have pos := Finset.card_pos.mpr (show (freeFor K f c).Nonempty from ⟨j,pureSubsetFree jp⟩)
  exact Finset.card_eq_one.mp (by omega)

theorem omissions (K : Candidate) {f : V → OperandId 20}
    (ho : ∀ v, Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f)
    {c j} (single : freeFor K f c = {j}) : Omissions K f c := by
  classical
  have broad (q) (hq : q ∈ core K.A K.B c) : q ∈ vertices K.A K.B j := by
    obtain ⟨s,_,sf,hit⟩ := corePureSign K ho (c := c) (p := q) hq
    exact (Finset.mem_singleton.mp (single ▸ sf)) ▸ (Finset.mem_inter.mp hit).1
  intro p hp
  let X := backupsOf K f c p
  have cp := (coreMem.mp hp).1
  refine ⟨X,fun w hw => (Finset.mem_filter.mp hw).1,actualBackupWidth K ho hp,fun w hw => (Finset.mem_filter.mp hw).2,?_⟩
  intro q dq
  obtain ⟨qp,hq⟩ := Finset.mem_erase.mp dq
  have qc := (coreMem.mp hq).1
  have req : p ∈ nearCover q := mem_nearCover.mpr (.inl ⟨cp.trans qc.symm,qp.symm⟩)
  obtain ⟨s,sp,ok⟩ := mem_realized K.covers (nearCovers _) (nearMinimal _) req
  have ps := mem_positions.mp sp
  have absent : q ∉ vertices K.A K.B s := by intro hit; have b := mem_nearCover.mp (ok hit); simp at b
  have adj {y} (hy : y ∈ vertices K.A K.B s) (yc : color y = !c) : plane.Adj q y :=
    (mem_nearCover.mp (ok hy)).resolve_left (fun h => negFlip c (yc.symm.trans (h.1.trans qc)))
  by_cases eq : s = f p
  · exact .inl (fun _ hy yc => adj (eq ▸ hy) yc)
  rcases Finset.mem_union.mp (backupSignDestination K ho pref cp ps eq) with sf|ex
  · exact (absent ((Finset.mem_singleton.mp (single ▸ sf)) ▸ broad q hq)).elim
  · obtain ⟨w,wu,ws⟩ := Finset.mem_image.mp ex
    have wc := (coreMem.mp (Finset.mem_sdiff.mp wu).1).1
    exact .inr ⟨w,Finset.mem_filter.mpr ⟨wu,ws ▸ ps⟩,near_mem.mpr (adj (ws ▸ (ho w).1) wc).symm,ws ▸ absent⟩

end Cached8101.Split
#print axioms Cached8101.Split.omissions
