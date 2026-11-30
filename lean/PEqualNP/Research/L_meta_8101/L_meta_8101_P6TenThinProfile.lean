import PEqualNP.Research.L_meta_8101.L_meta_8101_Cloud8101EightCoreTen
import PEqualNP.Research.L_meta_8101.L_meta_8101_P6SecondaryDemand
namespace Cached8101.Restricted
open SixCore (core coreMem taggedInCore)
attribute [local irreducible] core vertices near omissions
set_option maxHeartbeats 1100000
theorem smallBackupsConcentrate (K : Candidate) {f : V→OperandId 20}
    (ho : ∀v,Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f)
    {S} (tight : Matching.TightSet K (paired f).card S) {c}
    (b : (core K.A K.B (!c)).card=8) (fr : SmallFrame K f c) (u : V)
    (wide : ∀s∈secondary K f c fr.j,(omissions K (!c) s).card≤1)
    (others : ∀w∈core K.A K.B c,w≠u → (coreClients K f (!c) w).card≤1) :
    u∈core K.A K.B c \ tagged f c ∧ 3≤(tagged f (!c) ∩ vertices K.A K.B (f u)).card := by
  classical
  obtain ⟨a,k,_,_⟩ := tenAcrossEight K ho pref tight b
  let U := core K.A K.B c \ tagged f c
  let H (w : V) := tagged f (!c) ∩ vertices K.A K.B (f w)
  have sz : U.card=4 := by change (core K.A K.B c \ tagged f c).card=_; rw [Finset.card_sdiff_of_subset (taggedInCore ho pref c),a,taggedCount ho,k]
  have small (w) (wm : w∈U) (wu : w≠u) : (H w).card≤1 := by
    apply (Finset.card_le_card (t:=coreClients K f (!c) w) ?_).trans (others w (Finset.mem_sdiff.mp wm).1 wu)
    intro p pm
    obtain ⟨pt,ph⟩ := Finset.mem_inter.mp pm
    exact Finset.mem_filter.mpr ⟨taggedInCore ho pref _ pt,ph⟩
  have cover : tagged f (!c)⊆U.biUnion H := by
    intro p pt
    have need := secondaryTagBackup K ho pref tight (by omega) b fr wide pt
    obtain ⟨w,wm⟩ := Finset.card_pos.mp need
    obtain ⟨wu,wh⟩ := Finset.mem_filter.mp wm
    have mem : w∈U := by simpa only [extraOwners,Bool.not_not] using wu
    exact Finset.mem_biUnion.mpr ⟨w,mem,Finset.mem_inter.mpr ⟨pt,wh⟩⟩
  have demand := (Finset.card_le_card cover).trans (Finset.card_biUnion_le ..)
  rw [taggedCount ho,k] at demand
  have inside : u∈U := by
    by_contra out
    have cap := incidenceCap U (fun w => (H w).card) 1 (fun w wm => small w wm (fun e => out (e ▸ wm)))
    omega
  have cap := incidenceCap (U.erase u) (fun w => (H w).card) 1
    (fun w wm => small w (Finset.mem_erase.mp wm).2 (Finset.mem_erase.mp wm).1)
  have sum := Finset.sum_erase_add U (fun w => (H w).card) inside
  have cnt := Finset.card_erase_add_one inside
  exact ⟨inside,by change 3≤(H u).card; omega⟩

def TightSpare (K : Candidate) (f : V→OperandId 20) (c : Bool) (fr : SmallFrame K f c) (p : V) : Prop :=
  ∃s∈secondary K f c fr.j ∪ (core K.A K.B c \ tagged f c).image f,
      p∈vertices K.A K.B s ∧ ∃X : Finset V, X.card≤1 ∧ omissions K (!c) (f p)⊆X ∧
      ∀q∈core K.A K.B (!c), q≠p → q∈vertices K.A K.B s → q∈X
theorem thinProfile (K : Candidate) {f : V→OperandId 20}
    (ho : ∀v,Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f)
    {S} (tight : Matching.TightSet K (paired f).card S) {c}
    (b : (core K.A K.B (!c)).card=8) {s} (sm : s∈activePool K f c) (narrow : (sector K c s).card≤1) :
    ∃fr : SmallFrame K f c, ∃u∈core K.A K.B c \ tagged f c, sector K c s={u} ∧
      (∀w∈core K.A K.B c \ tagged f c,w≠u → (coreClients K f (!c) w).card=1) ∧
      ((s∈secondary K f c fr.j ∧ ∀p∈core K.A K.B (!c) \ tagged f (!c),TightSpare K f c fr p) ∨
       (s∉secondary K f c fr.j ∧ 3≤(tagged f (!c) ∩ vertices K.A K.B (f u)).card)) := by
  classical
  obtain ⟨a,k,one,allOwners⟩ := tenAcrossEight K ho pref tight b
  obtain ⟨T⟩ := tenEightPool K ho pref tight a b
  obtain ⟨u,ud,only,wide,others⟩ := tenThinRigidity K ho pref a T sm narrow
  have saturated {w} (wm : w∈core K.A K.B c \ tagged f c) (ne : w≠u) : (coreClients K f (!c) w).card=1 := by
    have act : w∈activeOppositeOwners K f c := allOwners ▸ wm
    obtain ⟨p,pm⟩ := (Finset.mem_filter.mp act).2
    have lo := Finset.card_pos.mpr (show (coreClients K f (!c) w).Nonempty from ⟨p,Finset.mem_filter.mpr (Finset.mem_inter.mp pm)⟩)
    have hi := others w (Finset.mem_sdiff.mp wm).1 ne
    omega
  by_cases sq : s∈secondary K f c T.frame.j
  · obtain ⟨w,wm,we,_⟩ := secondaryThinAnchor K ho pref tight a T sq narrow
    have wu : w=u := Finset.singleton_inj.mp (we.symm.trans only)
    refine ⟨T.frame,u,wu ▸ wm,only,fun _ => saturated,.inl ⟨sq,?_⟩⟩
    intro p pd
    have fm : f p∈activePool K f c := Finset.mem_union_right _ (Finset.mem_image_of_mem f pd)
    have ne := memUnused.mp (Finset.mem_sdiff.mp (Finset.mem_erase.mp sq).2).1 p
    exact coincidentSpare K ho pref T.frame (by omega) (Finset.mem_sdiff.mp pd).1 (wide _ fm ne)
  · have wq (t) (tm : t∈secondary K f c T.frame.j) : (omissions K (!c) t).card≤1 := by
      have np : t∉pureSigns K f (!c) := fun h => (Finset.mem_erase.mp tm).1 (Finset.mem_singleton.mp (T.frame.unique ▸ h))
      have active : t∈activePool K f c := Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp (Finset.mem_erase.mp tm).2).1,np⟩)
      have high := wide t active (fun e => sq (e ▸ tm))
      apply doubleOmitCap
      rw [Bool.not_not]
      omega
    obtain ⟨um,mass⟩ := smallBackupsConcentrate K ho pref tight b T.frame u wq others
    exact ⟨T.frame,u,um,only,fun _ => saturated,.inr ⟨sq,mass⟩⟩
end Cached8101.Restricted
#print axioms Cached8101.Restricted.smallBackupsConcentrate
#print axioms Cached8101.Restricted.thinProfile
