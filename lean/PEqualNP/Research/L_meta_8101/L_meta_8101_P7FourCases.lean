import PEqualNP.Research.L_meta_8101.L_meta_8101_P7FourRealize
import PEqualNP.Research.L_meta_8101.L_meta_8101_Cloud8101EightCoreProfile
namespace Cached8101.FullSix
open SixCore (core coreMem taggedInCore)
open Restricted
attribute [local irreducible] core vertices near omissions
set_option maxHeartbeats 420000
private theorem enumerated (U : Finset V) (n : U.card=4) (key : V→Nat) :
    ∃ W : Fin 4 ≃ ↥U,Monotone (fun i => key (W i).val) := by
  classical
  let rank (w : V) := 42*key w+w.val
  have inj : Function.Injective rank := by
    intro i j eq
    change 42*key i+i.val=42*key j+j.val at eq
    exact Fin.ext (by omega)
  let D := U.image rank
  have sz : D.card=4 := (Finset.card_image_of_injective _ inj).trans n
  let pick (u : ↥U) : ↥D := ⟨rank u,Finset.mem_image_of_mem _ u.property⟩
  have bij : Function.Bijective pick := by
    refine ⟨fun _ _ h => Subtype.ext (inj (congrArg Subtype.val h)),?_⟩
    intro d; obtain ⟨u,um,eq⟩ := Finset.mem_image.mp d.property
    exact ⟨⟨u,um⟩,Subtype.ext eq⟩
  let e := Equiv.ofBijective pick bij
  let W := (D.orderIsoOfFin sz).toEquiv.trans e.symm
  have eq (i) : rank (W i)=(D.orderIsoOfFin sz i).val := congrArg Subtype.val (e.apply_symm_apply _)
  refine ⟨W,fun i j ij => ?_⟩
  have h := (D.orderIsoOfFin sz).monotone ij
  change (D.orderIsoOfFin sz i).val≤(D.orderIsoOfFin sz j).val at h
  rw [←eq,←eq] at h
  change 42*key (W i)+(W i).val.val ≤42*key (W j)+(W j).val.val at h
  change key (W i).val≤key (W j).val
  omega

theorem coversCases (K : Candidate) {f : V→OperandId 20}
    (ho : ∀v,Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f)
    {S} (tight : Matching.TightSet K (paired f).card S) {c}
    (b : (core K.A K.B (!c)).card=8) :
    ∃mode∈({0,1,2}:Finset Nat), Nonempty (Diagram mode (decide ((pureSigns K f c).card=1))) := by
  classical
  obtain ⟨a,k,_,_⟩ := tenAcrossEight K ho pref tight b
  let U := core K.A K.B c \ tagged f c
  let X := core K.A K.B (!c) \ tagged f (!c)
  have size : U.card=4 := by
    dsimp only [U]; rw [Finset.card_sdiff_of_subset (taggedInCore ho pref c),a,taggedCount ho,k]
  have two : X.card=2 := by
    dsimp only [X]; rw [Finset.card_sdiff_of_subset (taggedInCore ho pref (!c)),b,taggedCount ho,k]
  let E := (X.orderIsoOfFin two).toEquiv
  obtain ⟨T⟩ := tenEightPool K ho pref tight a b
  let make (fr : SmallFrame K f c) (Z : TrimSix.Singles K f c fr) (W : Fin 4≃↥U) : Codes K f c :=
    ⟨fr,Z,U,Finset.Subset.rfl,fun _ _ _ um _ => um,W⟩
  have secondaryActive {fr : SmallFrame K f c} {t} (tm : t∈secondary K f c fr.j) : t∈activePool K f c := by
    have np : t∉pureSigns K f (!c) := fun m => (Finset.mem_erase.mp tm).1 (Finset.mem_singleton.mp (fr.unique ▸ m))
    exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp (Finset.mem_erase.mp tm).2).1,np⟩)
  have fromWidth {C : Codes K f c} (i : Fin 2)
      (w : C.s.z i∈secondary K f c C.fr.j → 2≤(sector K c (C.s.z i)).card) : (omitted C (aux i)).card≤1 := by
    unfold omitted; rw [lz]; split
    · rename_i q; exact doubleOmitCap K (by simpa only [Bool.not_not] using w q)
    · simp
  by_cases e : ∃s∈activePool K f c,(sector K c s).card≤1
  · obtain ⟨s,sm,sw⟩ := e
    obtain ⟨fr,u,um,only,small,_⟩ := thinProfile K ho pref tight b sm sw
    obtain ⟨u',_,singleton,wide,_⟩ := tenThinRigidity K ho pref a T sm sw
    obtain ⟨Z⟩ := TrimSix.singles K ho pref k (by omega) b fr
    let H := (U.orderIsoOfFin size).toEquiv
    let W := (Equiv.swap 0 (H.symm ⟨u,um⟩)).trans H
    have first : (W 0).val=u := by
      change (H (Equiv.swap 0 (H.symm ⟨u,um⟩) 0)).val=u
      rw [Equiv.swap_apply_left]; exact congrArg Subtype.val (H.apply_symm_apply _)
    let C : Codes K f c := make fr Z W
    have slim (i : Fin 4) (ne : i≠0) : (coreClients K f (!c) (C.w i).val).card≤1 := by
      apply Nat.le_of_eq
      apply small _ (W i).property
      intro eq
      exact ne (W.injective (Subtype.ext (eq.trans first.symm)))
    obtain ⟨I,_,_⟩ := rows C ho pref k b E
    have package (mode : Nat) (mem : mode∈({0,1,2}:Finset Nat)) (ne : mode≠0) (spec : CutSpec C mode) :
        ∃n∈({0,1,2}:Finset Nat), Nonempty (Diagram n (decide ((pureSigns K f c).card=1))) :=
      ⟨mode,mem,realize (C:=C) I ho pref tight k (show 9≤(core K.A K.B c).card by omega) b spec
        (fun eq => False.elim (ne eq))⟩
    by_cases sec : s∈secondary K f c fr.j
    · obtain ⟨i,iz⟩ := Z.allZ s sec
      have i0 : i=0 := Z.onlyThin i (iz ▸ sec) (iz ▸ sw)
      have sz : C.s.z 0=s := i0 ▸ iz
      have th : thinP C := ⟨sz ▸ sec,sz ▸ sw⟩
      apply package 1 (by decide) (by decide)
      refine ⟨?_,?_,fun _ => slim,?_,fun h => False.elim ((by decide : (1:Nat)≠0) h)⟩
      · intro j allow
        have nz : j≠0 := allow.resolve_left (by decide)
        exact fromWidth j (fun tm => by have h := wide _ (secondaryActive tm) (fun eq => nz (Z.injZ (eq.trans sz.symm))); omega)
      · intro _
        unfold omitted; rw [lz,sz,if_pos sec]
        intro q qm
        have uc := (coreMem.mp (Finset.mem_sdiff.mp um).1).1
        have inside : u∈sector K c s := only ▸ Finset.mem_singleton_self _
        change q∈near (W 0).val
        rw [first]
        exact omissionPencil (by simpa only [Bool.not_not] using uc) (Finset.mem_inter.mp inside).1 qm
      · intro _ p pd; exact extraCap ho pref (C:=C) (by omega) b th pd
    · apply package 2 (by decide) (by decide)
      refine ⟨?_,fun h => False.elim ((by decide : (2:Nat)≠1) h),fun _ => slim,fun h => False.elim (h rfl),fun h => False.elim ((by decide : (2:Nat)≠0) h)⟩
      · intro j _; apply fromWidth
        intro qm; have h := wide _ (secondaryActive qm) (fun eq => sec (eq ▸ qm)); omega
  · push_neg at e
    have wide (s) (sm : s∈activePool K f c) : 2≤(sector K c s).card := e s sm
    let mem (i : Fin 2) (u : V) := (E i).val∈vertices K.A K.B (f u)
    let key (u : V) := (if mem 0 u then 0 else 2)+(if mem 1 u then 0 else 1)
    obtain ⟨W,order⟩ := enumerated U size key
    obtain ⟨Z⟩ := TrimSix.singles K ho pref k (by omega) b T.frame
    let C : Codes K f c := make T.frame Z W
    obtain ⟨I,h6,h7⟩ := rows C ho pref k b E
    refine ⟨0,by decide,realize I ho pref tight k (by omega) b (mode:=0) ⟨?_,?_,?_,?_,?_⟩ ?_⟩
    · intro i _; exact fromWidth i (fun tm => wide _ (secondaryActive tm))
    · intro h; exact False.elim ((by decide : (0:Nat)≠1) h)
    · intro h; exact False.elim (h rfl)
    · intro _ p pd
      have w := wide (f p) (Finset.mem_union_right _ (Finset.mem_image_of_mem f pd))
      exact doubleOmitCap K (by simpa only [Bool.not_not] using w)
    · intro _ p pd
      by_cases pt : p∈tagged f (!c)
      · exact widePoolTagBackup K ho pref tight (by omega) b T.frame wide pt
      · exact wideExtraBackup K ho pref tight (by omega) b T.frame wide pd pt
    · intro _ i j ij
      have le := order (show i≤j by change i.val≤j.val; omega)
      rw [h6,h7]
      change (mem 0 (W j) → mem 0 (W i)) ∧ ((mem 0 (W i) ↔ mem 0 (W j)) → mem 1 (W j) → mem 1 (W i))
      change key (W i)≤key (W j) at le
      by_cases a : mem 0 (W i) <;> by_cases b : mem 0 (W j) <;> by_cases d : mem 1 (W i) <;> by_cases e : mem 1 (W j) <;> simp [key,a,b,d,e] at le ⊢
end Cached8101.FullSix
#print axioms Cached8101.FullSix.coversCases
