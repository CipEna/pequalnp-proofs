import PEqualNP.Research.L_meta_8101.L_meta_8101_LocalizationCaps
namespace Cached8101
open SixCore (core coreMem taggedInCore)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem fourCapacityArithmetic : ∀ a b c d : Fin 8,
    a.val + b.val + c.val + d.val = 18 →
    9 ≤ receiverCap a.val + receiverCap b.val + receiverCap c.val + receiverCap d.val →
    8 ≤ targetCap a.val + targetCap b.val + targetCap c.val + targetCap d.val → False := by decide

theorem noMixedNine (K : Candidate) {f : V → OperandId 20}
    (ho : ∀ v, Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f)
    (four : (paired f).card = 4) (c : Bool) (nine : (core K.A K.B c).card = 9)
    (eight : (core K.A K.B (!c)).card = 8) : False := by
  classical
  let D := core K.A K.B c
  let E := core K.A K.B (!c)
  let U := extraOwners K f (!c)
  let C := coreClients K f c
  let d (w : V) := (C w).card
  have uc : U.card = 4 := by
    have cnt := (taggedCount ho (!c)).trans four
    have diff := Finset.card_sdiff_add_card_eq_card (taggedInCore ho pref (!c))
    change (core K.A K.B (!c) \ tagged f (!c)).card = 4
    omega
  have mass : ∑ w ∈ U, d w = 18 := by
    calc
      _ = ∑ p ∈ D, (backupsOf K f c p).card := by
        simp only [d,U,D,C,coreClients,backupsOf,Finset.card_eq_sum_ones,Finset.sum_filter]
        exact Finset.sum_comm
      _ = ∑ _p ∈ D, 2 := Finset.sum_congr rfl (fun p hp => nineHasTwoBackups K ho pref four hp (by omega))
      _ = 18 := by simp [D,nine]
  have localize {p y} (pd : p ∈ D) (yp : y ∈ vertices K.A K.B (f p)) (cy : color y ≠ c) :
      ∃ w ∈ U, p ∈ C w ∧ (C w).erase p ⊆ near y := by
    obtain ⟨w,wu,pw,loc⟩ := localizedCoreBackup K ho pref four pd (by omega) yp cy
    refine ⟨w,wu,Finset.mem_filter.mpr ⟨pd,pw⟩,?_⟩
    intro t ht
    obtain ⟨tp,tc⟩ := Finset.mem_erase.mp ht
    obtain ⟨td,tw⟩ := Finset.mem_filter.mp tc
    exact near_mem.mpr (loc t tw (coreMem.mp td).1 tp).symm
  have allP : D ⊆ U.biUnion (fun w => receivers (C w)) := by
    intro p pd
    obtain ⟨y,yp,cy⟩ := otherOnOwned ho pd
    obtain ⟨w,wu,pw,loc⟩ := localize pd yp cy
    exact Finset.mem_biUnion.mpr ⟨w,wu,Finset.mem_filter.mpr ⟨pw,y,loc⟩⟩
  have allY : E ⊆ U.biUnion (fun w => targets (C w) E) := by
    intro y ye
    obtain ⟨z,zy,cz⟩ := otherOnOwned ho ye
    obtain ⟨p,pu,yp,_⟩ := localizedCoreBackup K ho pref four ye (by omega) zy cz
    have pd : p ∈ D := by simpa [D] using (Finset.mem_sdiff.mp pu).1
    have cy := (coreMem.mp ye).1
    obtain ⟨w,wu,pw,loc⟩ := localize pd yp (fun eq => negFlip c (cy.symm.trans eq))
    exact Finset.mem_biUnion.mpr ⟨w,wu,Finset.mem_filter.mpr ⟨ye,p,pw,loc⟩⟩
  have pencil (w z : V) : (near z ∩ C w).card ≤ 4 := by
    have sub : C w ⊆ D := Finset.filter_subset _ _
    exact (Finset.card_le_card (Finset.inter_subset_inter Finset.Subset.rfl sub)).trans
      (corePencilsAtMostFour K ho pref four c z)
  have R : 9 ≤ ∑ w ∈ U, receiverCap (d w) := calc
    9 = D.card := nine.symm
    _ ≤ _ := Finset.card_le_card allP
    _ ≤ _ := Finset.card_biUnion_le
    _ ≤ _ := Finset.sum_le_sum fun w _ => receiverLimit (C w) (pencil w)
  have T : 8 ≤ ∑ w ∈ U, targetCap (d w) := calc
    8 = E.card := eight.symm
    _ ≤ _ := Finset.card_le_card allY
    _ ≤ _ := Finset.card_biUnion_le
    _ ≤ _ := Finset.sum_le_sum fun w _ => targetLimit (C w) E (pencil w) eight
  have short (w) (wu : w ∈ U) : d w < 8 :=
    Nat.lt_succ_of_le (sevenClientCap K ho pref four wu (by omega))
  obtain ⟨a,b,x,z,ab,ax,az,bx,bz,xz,eq⟩ := Finset.card_eq_four.mp uc
  have mem {w} (hw : w ∈ ({a,b,x,z} : Finset V)) : w ∈ U := eq ▸ hw
  apply fourCapacityArithmetic ⟨d a,short a (mem (by simp))⟩ ⟨d b,short b (mem (by simp))⟩
    ⟨d x,short x (mem (by simp))⟩ ⟨d z,short z (mem (by simp))⟩
  · simpa [eq,ab,ax,az,bx,bz,xz,Nat.add_assoc] using mass
  · simpa [eq,ab,ax,az,bx,bz,xz,Nat.add_assoc] using R
  · simpa [eq,ab,ax,az,bx,bz,xz,Nat.add_assoc] using T

end Cached8101
#print axioms Cached8101.noMixedNine
