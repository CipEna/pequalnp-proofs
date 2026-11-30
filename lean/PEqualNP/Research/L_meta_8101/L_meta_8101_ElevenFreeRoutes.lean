import PEqualNP.Research.L_meta_8101.L_meta_8101_UniquePureTen
namespace Cached8101.Restricted
open SixCore (core coreMem taggedInCore)

theorem incidenceCap {α : Type} (R : Finset α) (n : α → Nat) (b : Nat)
    (h : ∀ s ∈ R, n s ≤ b) : (∑ s ∈ R, n s) ≤ R.card * b := by
  simpa using Finset.sum_le_sum h

theorem individualFloor {α : Type} [DecidableEq α] {R : Finset α} {n : α → Nat} {b k : Nat}
    (h : ∀ s ∈ R, n s ≤ b) (load : k ≤ ∑ s ∈ R, n s) {s} (sr : s ∈ R) :
    k ≤ (R.card-1)*b+n s := by
  have e := Finset.sum_erase_add R n sr
  have sz := Finset.card_erase_add_one sr
  have cap := incidenceCap (R.erase s) n b (fun t ht => h t (Finset.mem_erase.mp ht).2)
  rw [show R.card-1 = (R.erase s).card by omega]
  omega

theorem smallBackupThin (K : Candidate) {f : V → OperandId 20}
    (ho : ∀ v, Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f)
    {c} (om : Split.Omissions K f c) (tags : 4 ≤ (tagged f c).card)
    (seven : 7 ≤ (core K.A K.B c).card) {p} (pd : p ∈ core K.A K.B c)
    (one : (backupsOf K f c p).card ≤ 1) : (sector K (!c) (f p)).card ≤ 1 := by
  classical
  let D := core K.A K.B c
  obtain ⟨X,hx,_,att,uses⟩ := om p pd
  have sub : X ⊆ backupsOf K f c p := fun w wx => Finset.mem_filter.mpr ⟨hx wx,att w wx⟩
  have xc := (Finset.card_le_card sub).trans one
  let Z := X.biUnion near
  have cap : (D ∩ Z).card ≤ 4 := (meetUnionCap D X 4 (fun w _ =>
    Split.corePencilsAtMostFour K ho pref c om tags w)).trans (by omega)
  have rem := Finset.card_sdiff_add_card_inter D Z
  have sizes : 7 ≤ D.card := seven
  obtain ⟨q,qh,r,rh,qr⟩ := Finset.one_lt_card.mp (show 1 < ((D \ Z).erase p).card by
    rw [Finset.card_erase_eq_ite]; split <;> omega)
  have line (v) (hv : v ∈ (D \ Z).erase p) : sector K (!c) (f p) ⊆ near v := by
    obtain ⟨vp,h⟩ := Finset.mem_erase.mp hv
    obtain ⟨vd,out⟩ := Finset.mem_sdiff.mp h
    have own := (uses v (Finset.mem_erase.mpr ⟨vp,vd⟩)).resolve_right (fun ⟨w,wx,vw,_⟩ => out (Finset.mem_biUnion.mpr ⟨w,wx,vw⟩))
    exact fun y hy => near_mem.mpr (own y (Finset.mem_inter.mp hy).1 (mem_sameColor.mp (Finset.mem_inter.mp hy).2))
  have incl : sector K (!c) (f p) ⊆ near q ∩ near r := fun y hy => Finset.mem_inter.mpr ⟨line q qh hy,line r rh hy⟩
  exact (Finset.card_le_card incl).trans (commonSmall q r qr)

theorem twoPencilsPlusPoint {D : Finset V} {c p y z} (yc : color y = c) (zc : color z = c)
    (cover : D ⊆ near y ∪ insert p (near z)) : D.card ≤ 10 := by
  classical
  let X : Finset V := {y,z}
  have w : X.card ≤ 2 := (Finset.card_insert_le _ _).trans (by simp)
  have cc : X ⊆ sameColor c := by
    intro a ha
    rcases Finset.mem_insert.mp ha with eq|h
    · exact mem_sameColor.mpr (eq ▸ yc)
    · exact mem_sameColor.mpr ((Finset.mem_singleton.mp h) ▸ zc)
  have sub : D ⊆ insert p (X.biUnion near) := by
    intro x hx
    rcases Finset.mem_union.mp (cover hx) with a|b
    · exact Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨y,by simp [X],a⟩)
    · rcases Finset.mem_insert.mp b with eq|xz
      · exact Finset.mem_insert.mpr (.inl eq)
      · exact Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨z,by simp [X],xz⟩)
  have le := (Finset.card_le_card sub).trans (Finset.card_insert_le _ _)
  have bound := SixCore.unionSize X cc
  omega

theorem elevenActiveFree (K : Candidate) {f : V → OperandId 20}
    (ho : ∀ v, Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f) (five : (paired f).card = 5)
    {c} (eleven : 11 ≤ (core K.A K.B c).card)
    (active : freeFor K f c ⊆ pencilDestinations K f c) :
    ∀ s ∈ freeFor K f c, 5 ≤ (sector K c s).card ∧ (Split.clients K f c s).card ≤ 1 := by
  classical
  let D := core K.A K.B c
  let F := freeFor K f c
  let S := sector K c
  have shape (s) (sf : s ∈ F) := (Finset.mem_filter.mp (active sf)).2
  have small (s) (sf : s ∈ F) : (S s).card ≤ 6 := by
    obtain ⟨p,y,_,inc⟩ := shape s sf
    have b := (Finset.card_le_card inc).trans (Finset.card_insert_le p (near y))
    rw [nearFive] at b
    exact b
  have cover : D ⊆ F.biUnion S := coreInFree K ho c
  have cap := (Finset.card_le_card cover).trans (Finset.card_biUnion_le_card_mul F S 6 small)
  have fw : F.card ≤ 2 := fiveFreeWidth K ho pref five c
  change 11 ≤ D.card at eleven
  have size : F.card = 2 := by omega
  intro s sf
  have sf' : s ∈ F := sf
  have er := Finset.card_erase_add_one sf'
  obtain ⟨t,eq⟩ := Finset.card_eq_one.mp (show (F.erase s).card = 1 by omega)
  have tf : t ∈ F := (Finset.mem_erase.mp (show t ∈ F.erase s from eq ▸ Finset.mem_singleton_self t)).2
  have parts : D ⊆ S s ∪ S t := by
    have f : F = insert s {t} := (Finset.insert_erase sf').symm.trans (congrArg (insert s) eq)
    simpa only [f,Finset.biUnion_insert,Finset.singleton_biUnion] using cover
  have two := (Finset.card_le_card parts).trans (Finset.card_union_le _ _)
  have ot := small t tf
  have large : 5 ≤ (S s).card := by omega
  refine ⟨large,?_⟩
  by_contra! many
  obtain ⟨y,yc,ys⟩ := (Split.twoClientShape K f c s (by omega)).resolve_left (by change ¬ (S s).card ≤ 3; omega)
  obtain ⟨p,z,zc,zs⟩ := shape t tf
  have b := twoPencilsPlusPoint yc zc (parts.trans (Finset.union_subset_union ys zs))
  omega

end Cached8101.Restricted
#print axioms Cached8101.Restricted.smallBackupThin
#print axioms Cached8101.Restricted.elevenActiveFree
