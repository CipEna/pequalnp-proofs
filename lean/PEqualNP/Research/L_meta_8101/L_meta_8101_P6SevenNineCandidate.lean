import PEqualNP.Research.L_meta_8101.L_meta_8101_P6SevenNinePencils
import PEqualNP.Research.L_meta_8101.L_meta_8101_P6FrameLocalization
import PEqualNP.Research.L_meta_8101.L_meta_8101_SixMatePencil
namespace Cached8101.SevenNine
open SixCore (core coreMem taggedInCore)
open Restricted
open SevenTenProjection (P A M mate line Diagram)
open PeerSix (pull pullMem pullCard)
attribute [local irreducible] core vertices near omissions label vertex secondary PeerSix.pull
set_option maxHeartbeats 1500000
variable {K : Candidate} {f : V→OperandId 20} {c} {fr : SmallFrame K f c} {n : Nat}
theorem diagramOf {R : Ports K f c fr n} (I : Indices R)
    (ho : ∀v,Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f)
    {S} (tight : Matching.TightSet K (paired f).card S) (seven : (paired f).card=7) (small : (core K.A K.B (!c)).card=8)
    (lo : 3≤n) (hi : n≤4) : Nonempty (Diagram n) := by
  classical
  let adj (i : M) := pull I.p (pencil I i)
  let hold (i : A) := pull I.p (vertices K.A K.B (label R i))
  let Q := secondary K f c fr.j
  let omitted (i : A) := omitAt R i
  let miss (i : A) := pull I.p (omitted i)
  have point := I.point
  refine ⟨⟨adj,hold,miss,?_,?_,?_,?_,?_,?_,?_⟩⟩
  · intro p hp
    have tag := I.taggedM ⟨p.val,hp⟩
    have degree := Plane21.matchedPencilThreeSix K ho pref tight (by omega) fr.unique (by simpa only [Bool.not_not] using tag)
    apply le_trans (pullCard I.injP (B:=near (I.m ⟨p.val,hp⟩) ∩ core K.A K.B (!c)) ?_) degree
    intro q qm
    exact Finset.mem_inter.mpr ⟨pm I p hp ▸ pullMem.mp qm,point q⟩
  · intro m l ne
    have sub : ((adj m ∩ adj l).image I.p) ⊆ pencil I m ∩ pencil I l := by
      intro v hh; obtain ⟨p,pm,rfl⟩ := Finset.mem_image.mp hh
      exact Finset.mem_inter.mpr ⟨pullMem.mp (Finset.mem_inter.mp pm).1,pullMem.mp (Finset.mem_inter.mp pm).2⟩
    have b := (Finset.card_le_card sub).trans (pencilsCross I ho pref tight ne)
    simpa only [Finset.card_image_of_injective _ I.injP] using b
  · intro i high
    change (pull I.p (omitted i)).card≤1
    apply (pullCard I.injP (S:=omitted i) (B:=omitted i) (fun _ h => pullMem.mp h)).trans
    dsimp only [omitted,omitAt]
    split
    · rename_i iq
      let z : Fin 3 := ⟨i.val-2,by have := i.isLt; omega⟩
      have eq : aux z=i := Fin.ext (by change 2+(i.val-2)=i.val; omega)
      rw [← eq,lz] at iq ⊢
      exact R.wide z iq (by change n ≤ 2+(i.val-2); omega)
    · simp
  · intro p hp
    let X := (Finset.univ : Finset A).filter fun i => p∈hold i
    let J := ((positions K.A K.B (I.p p)).erase (f (I.p p))).erase fr.j
    have sub : X.image (label R) ⊆ J := by
      intro s sm
      obtain ⟨i,im,rfl⟩ := Finset.mem_image.mp sm
      have h := labelNe I p hp i
      exact Finset.mem_erase.mpr ⟨h.2,Finset.mem_erase.mpr ⟨h.1,mem_positions.mpr (pullMem.mp (Finset.mem_filter.mp im).2)⟩⟩
    have cap : J.card≤2 := twoSpares K (mem_positions.mpr (ho _).1) (mem_positions.mpr (fr.big (point p)))
      (memUnused.mp (Finset.mem_sdiff.mp fr.dest).1 _)
    have b := (Finset.card_le_card sub).trans cap
    simpa only [Finset.card_image_of_injective _ (linj R ho)] using b
  · intro p h u same yes
    let r : P := ⟨p.val+1,by omega⟩
    let bit (v : P) (i : A) := decide (I.p v∈vertices K.A K.B (label R i))
    have eq (v i) : bit v i=true ↔ v∈hold i := by simp only [bit,decide_eq_true_eq,hold,pullMem]
    have ord : PeerSix.score (bit p)≤PeerSix.score (bit r) := I.order (a:=⟨p.val,by omega⟩) (b:=⟨p.val+1,h⟩) (by change p.val≤p.val+1; omega)
    apply (eq p u).mp
    apply PeerSix.sortSound (bit p) (bit r) u ord _ ((eq r u).mpr yes)
    intro i iu
    have e := (eq p i).trans ((same i iu).trans (eq r i).symm)
    cases x : bit p i <;> cases y : bit r i <;> simp_all only [Bool.false_eq_true,iff_false,iff_true,not_true_eq_false]
  · intro p q htag ne
    have mc := mem_sameColor.mp (Finset.mem_filter.mp (I.taggedM ⟨p.val,htag⟩)).1
    have mh : I.m ⟨p.val,htag⟩∈vertices K.A K.B (f (I.p p)) := I.partner ⟨p.val,htag⟩ ▸ (ho _).1
    rcases frameDeletion K ho pref fr (coreMem.mp (point p)).1 mc mh (point q) (I.injP.ne ne.symm) with hp|⟨u,um,ph,qh,inc⟩|⟨s,sq,ph,qh,om⟩
    · exact .inl (pullMem.mpr (pm I p htag ▸ hp))
    · let i := R.w.symm ⟨u,um⟩
      have we : (R.w i).val=u := congrArg Subtype.val (R.w.apply_symm_apply _)
      have id := (lu R i).trans (congrArg f we)
      refine .inr ⟨own i,pullMem.mpr (id ▸ ph),fun h => qh (id ▸ pullMem.mp h),?_⟩
      have ii : (own i).val<n := by change i.val<n; have := i.isLt; omega
      rw [if_pos ii]
      exact pullMem.mpr (by rw [pu,we]; exact inc)
    · obtain ⟨z,ze⟩ := R.allZ s sq
      have id := (lz R z).trans ze
      refine .inr ⟨aux z,pullMem.mpr (id ▸ ph),fun h => qh (id ▸ pullMem.mp h),?_⟩
      split
      · rename_i small
        by_cases zero : z=0
        · subst z; apply pullMem.mpr; rw [pv]; simpa only [omitAt,id,if_pos (show s∈secondary K f c fr.j from sq)] using om
        · have pos : 0 < z.val := by by_contra! zz; exact zero (Fin.ext (by change z.val=0; omega))
          have one : z=1 := Fin.ext (by change 2+z.val<n at small; change z.val=1; omega)
          have anch := R.special z (ze ▸ sq) pos small (ze ▸ om)
          subst z; exact pullMem.mpr (ps (I:=I) ▸ anch)
      · apply pullMem.mpr
        simpa only [omitted,omitAt,id,if_pos (show s∈secondary K f c fr.j from sq)] using om
  · intro p htag
    let m := I.m ⟨p.val,htag⟩
    have mc : color m=c := mem_sameColor.mp (Finset.mem_filter.mp (I.taggedM ⟨p.val,htag⟩)).1
    have mh : m∈vertices K.A K.B (f (I.p p)) := I.partner ⟨p.val,htag⟩ ▸ (ho m).1
    obtain ⟨s,sm,ps,loc⟩ := frameLocalized K ho pref fr (by omega) (point p) mc mh
    have lift (i : A) (eq : label R i=s) : p∈hold i ∧ ∀q : P,q≠p → q∈hold i → q∈adj (mate p) := by
      refine ⟨pullMem.mpr (eq ▸ ps),?_⟩
      intro q qp qh
      exact pullMem.mpr (pm I p htag ▸ loc _ (point q) (I.injP.ne qp) (eq ▸ pullMem.mp qh))
    rcases Finset.mem_union.mp sm with sq|ownSide
    · obtain ⟨z,ze⟩ := R.allZ s sq
      exact ⟨aux z,lift _ ((lz R z).trans ze)⟩
    · obtain ⟨u,um,us⟩ := Finset.mem_image.mp ownSide
      let i := R.w.symm ⟨u,um⟩
      have we : (R.w i).val=u := congrArg Subtype.val (R.w.apply_symm_apply _)
      exact ⟨own i,lift _ ((lu R i).trans ((congrArg f we).trans us))⟩
end Cached8101.SevenNine
#print axioms Cached8101.SevenNine.diagramOf
