import PEqualNP.Research.L_meta_8101.L_meta_8101_P6TenCoordinates
import PEqualNP.Research.L_meta_8101.L_meta_8101_SixMatePencil
namespace Cached8101.TenProjection
open SixCore (core coreMem taggedInCore)
open Restricted
open PeerSix (pull pullMem pullCard)
attribute [local irreducible] core vertices near omissions label vertex secondary PeerSix.pull
set_option maxHeartbeats 1500000
variable {K : Candidate} {f : V→OperandId 20} {c} {T : TenPool K f c} {n : Nat}
theorem diagramOf {R : Ports K f c T n} (I : Indices R)
    (ho : ∀v,Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f)
    {S} (tight : Matching.TightSet K (paired f).card S) (eight : (paired f).card=8)
    (lo : 2≤n) (hi : n≤3) : Nonempty (Diagram n) := by
  classical
  let adj (i : M) := pull I.p (near (vertex I i))
  let hold (i : A) := pull I.p (vertices K.A K.B (label R i))
  let Q := secondary K f c T.frame.j
  let omitted (i : A) := if label R i∈Q then omissions K (!c) (label R i) else ∅
  let miss (i : A) := pull I.p (omitted i)
  have point (p) := taggedInCore ho pref (!c) (I.taggedP p)
  refine ⟨⟨adj,hold,miss,?_,?_,?_,?_,?_,?_⟩⟩
  · intro p
    have tag := I.taggedM p
    have degree := Plane21.matchedPencilThreeSix K ho pref tight (by omega) T.frame.unique (by simpa only [Bool.not_not] using tag)
    apply le_trans (pullCard I.injP (B:=near (I.m p) ∩ core K.A K.B (!c)) ?_) degree
    intro q qm
    exact Finset.mem_inter.mpr ⟨vm I p ▸ pullMem.mp qm,point q⟩
  · intro m l ne
    have sub : ((adj m ∩ adj l).image I.p) ⊆ near (vertex I m) ∩ near (vertex I l) := by
      intro v hh; obtain ⟨p,pm,rfl⟩ := Finset.mem_image.mp hh
      exact Finset.mem_inter.mpr ⟨pullMem.mp (Finset.mem_inter.mp pm).1,pullMem.mp (Finset.mem_inter.mp pm).2⟩
    have b := (Finset.card_le_card sub).trans (commonSmall _ _ ((vinj I ho).ne ne))
    simpa only [Finset.card_image_of_injective _ I.injP] using b
  · intro i high
    change (pull I.p (omitted i)).card≤1
    apply (pullCard I.injP (S:=omitted i) (B:=omitted i) (fun _ h => pullMem.mp h)).trans
    dsimp only [omitted]
    split
    · rename_i iq
      let z : Fin 3 := ⟨i.val-2,by have := i.isLt; omega⟩
      have eq : aux z=i := Fin.ext (by change 2+(i.val-2)=i.val; omega)
      rw [← eq,lz] at iq ⊢
      exact R.wide z iq (by change n ≤ 2+(i.val-2); omega)
    · simp
  · intro p
    let X := (Finset.univ : Finset A).filter fun i => p∈hold i
    let J := ((positions K.A K.B (I.p p)).erase (f (I.p p))).erase T.frame.j
    have sub : X.image (label R) ⊆ J := by
      intro s sm
      obtain ⟨i,im,rfl⟩ := Finset.mem_image.mp sm
      have h := labelNe I p i
      exact Finset.mem_erase.mpr ⟨h.2,Finset.mem_erase.mpr ⟨h.1,mem_positions.mpr (pullMem.mp (Finset.mem_filter.mp im).2)⟩⟩
    have cap : J.card≤2 := twoSpares K (mem_positions.mpr (ho _).1) (mem_positions.mpr (T.frame.big (point p)))
      (memUnused.mp (Finset.mem_sdiff.mp T.frame.dest).1 _)
    have b := (Finset.card_le_card sub).trans cap
    simpa only [Finset.card_image_of_injective _ (linj R ho)] using b
  · intro p h u same yes
    let r : P := ⟨p.val+1,h⟩
    let bit (v : P) (i : A) := decide (I.p v∈vertices K.A K.B (label R i))
    have eq (v i) : bit v i=true ↔ v∈hold i := by simp only [bit,decide_eq_true_eq,hold,pullMem]
    have ord : PeerSix.score (bit p)≤PeerSix.score (bit r) := I.order (a:=p) (b:=r) (by change p.val≤p.val+1; omega)
    apply (eq p u).mp
    apply PeerSix.sortSound (bit p) (bit r) u ord _ ((eq r u).mpr yes)
    intro i iu
    have e := (eq p i).trans ((same i iu).trans (eq r i).symm)
    cases x : bit p i <;> cases y : bit r i <;> simp_all only [Bool.false_eq_true,iff_false,iff_true,not_true_eq_false]
  · intro p q ne
    have mc := mem_sameColor.mp (Finset.mem_filter.mp (I.taggedM p)).1
    rcases deletionAlternatives K ho pref T (I.taggedP p) mc (I.partner p) (point q) (I.injP.ne ne.symm) with hp|⟨u,um,ph,qh,inc⟩|⟨s,sq,ph,qh,om⟩
    · exact .inl (pullMem.mpr (vm I p ▸ hp))
    · let i := R.w.symm ⟨u,um⟩
      have we : (R.w i).val=u := congrArg Subtype.val (R.w.apply_symm_apply _)
      have id := (lu R i).trans (congrArg f we)
      refine .inr ⟨own i,pullMem.mpr (id ▸ ph),fun h => qh (id ▸ pullMem.mp h),?_⟩
      have ii : (own i).val<n := by change i.val<n; have := i.isLt; omega
      rw [if_pos ii]
      exact pullMem.mpr ((vl I i).trans we ▸ inc)
    · obtain ⟨z,ze⟩ := R.allZ s sq
      have id := (lz R z).trans ze
      refine .inr ⟨aux z,pullMem.mpr (id ▸ ph),fun h => qh (id ▸ pullMem.mp h),?_⟩
      split
      · rename_i small
        change 2+z.val<n at small
        have anch := R.special z (ze ▸ sq) small (ze ▸ om)
        have az : aux z=2 := Fin.ext (by change 2+z.val=2; omega)
        exact pullMem.mpr (az ▸ firstLine I ▸ anch)
      · apply pullMem.mpr
        simpa only [omitted,id,if_pos (show s∈Q from sq)] using om
end Cached8101.TenProjection
#print axioms Cached8101.TenProjection.diagramOf
