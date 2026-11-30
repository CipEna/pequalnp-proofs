import PEqualNP.Research.L_meta_8101.L_meta_8101_P12TriangleCost
import PEqualNP.Research.L_meta_8101.L_meta_8101_P9Diagonal
import PEqualNP.Research.L_meta_8101.L_meta_8101_P11TailWindows
namespace Cached8101.Cross.Packing
attribute [local irreducible] near
set_option maxHeartbeats 1400000
variable {T M : Finset V} {J : Finset (OperandId 20)} (D : Packing T M J)
theorem tripleFrame {c} (tp:T⊆sameColor c) (mp:M⊆sameColor (!c)) {s} (three:(D.group s).card=3) :
    TriangleFrame c (D.group s) ((D.group s).image D.mate):=by
  classical
  let P:=D.group s
  have sub : P⊆T:=Finset.filter_subset _ _
  have inj : Set.InjOn D.mate ↑P:=fun x hx y hy=>D.unique (sub hx) (sub hy)
  have nod (p) (pm:p∈P) : p∉near (D.mate p):=by
    intro edge
    have m:p∈D.diagonalGroup s:=Finset.mem_filter.mpr ⟨pm,edge⟩
    exact Finset.notMem_empty _ (Finset.card_eq_zero.mp ((D.diagonalCaps s).2 three) ▸ m)
  have link {p q} (pm:p∈P) (qm:q∈P) : p∈near (D.mate q) ↔ p≠q:=by
    constructor
    · rintro e rfl; exact nod _ pm e
    · exact D.cross q (sub qm) p (sub pm) ((Finset.mem_filter.mp qm).2.trans (Finset.mem_filter.mp pm).2.symm)
  have cnt (p) (pm:p∈P) : (P.erase p).card=2:=by
    have eq:=Finset.card_erase_add_one pm; change P.card=3 at three; omega
  refine ⟨sub.trans tp,Finset.image_subset_iff.mpr (fun p pm=>mp (D.mates p (sub pm))),three,
    (Finset.card_image_of_injOn inj).trans three,?_,?_⟩
  · intro p pm
    have eq : (P.image D.mate).filter (fun y=>y∈near p)=(P.erase p).image D.mate:=by
      ext y
      constructor
      · intro ym; obtain ⟨mem,edge⟩:=Finset.mem_filter.mp ym
        obtain ⟨q,qm,rfl⟩:=Finset.mem_image.mp mem
        have ne: p≠q:=(link pm qm).mp (near_mem.mpr (near_mem.mp edge).symm)
        exact Finset.mem_image.mpr ⟨q,Finset.mem_erase.mpr ⟨ne.symm,qm⟩,rfl⟩
      · intro ym; obtain ⟨q,qe,rfl⟩:=Finset.mem_image.mp ym
        obtain ⟨ne,qm⟩:=Finset.mem_erase.mp qe
        exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨q,qm,rfl⟩,near_mem.mpr (near_mem.mp ((link pm qm).mpr ne.symm)).symm⟩
    change ((P.image D.mate).filter (fun y=>y∈near p)).card=2
    rw [eq,Finset.card_image_of_injOn (fun x hx y hy=>inj (Finset.mem_erase.mp hx).2 (Finset.mem_erase.mp hy).2),cnt p pm]
  · intro l lm; obtain ⟨p,pm,rfl⟩:=Finset.mem_image.mp lm
    have eq:P.filter (fun y=>y∈near (D.mate p))=P.erase p:=by
      ext y
      simp only [Finset.mem_filter,Finset.mem_erase]
      constructor
      · rintro ⟨ym,edge⟩; exact ⟨(link ym pm).mp edge,ym⟩
      · rintro ⟨ne,ym⟩; exact ⟨ym,(link ym pm).mpr ne⟩
    change (P.filter (fun y=>y∈near (D.mate p))).card=2
    rw [eq,cnt p pm]

theorem tripleSpill {c} {A B:Finset V} (ap:A⊆sameColor c) (bp:B⊆sameColor (!c)) (ta:T⊆A) (mb:M⊆B)
    {s} (three:(D.group s).card=3) (large:10≤B.card) (tight:edges A B+24<2*A.card+2*B.card) :
    ∃p∈D.group s,2<degree B p:=by
  by_contra! iso
  have F:=D.tripleFrame (ta.trans ap) (mb.trans bp) three
  have cost:=F.isolationCost ap bp ((Finset.filter_subset _ _).trans ta)
    (Finset.image_subset_iff.mpr fun q qm=>mb (D.mates q (Finset.mem_filter.mp qm).1)) iso large
  omega
theorem atMostOneTriple {c} {A B:Finset V} (ap:A⊆sameColor c) (bp:B⊆sameColor (!c)) (ta:T⊆A) (mb:M⊆B)
    (aa:A.card=10) (bb:B.card=10) (e:edges A B=15) : D.triples.card≤1:=by
  classical
  by_contra! more
  obtain ⟨i,im,j,jm,ij⟩:=Finset.one_lt_card.mp more
  have cl:edges A B+24<2*A.card+2*B.card:=by omega
  obtain ⟨p,pm,dp⟩:=D.tripleSpill ap bp ta mb (Finset.mem_filter.mp im).2 bb.ge cl
  obtain ⟨q,qm,dq⟩:=D.tripleSpill ap bp ta mb (Finset.mem_filter.mp jm).2 bb.ge cl
  have ne:p≠q:=by rintro rfl; exact ij ((Finset.mem_filter.mp pm).2.symm.trans (Finset.mem_filter.mp qm).2)
  have sub:({p,q}:Finset V)⊆A:=by
    intro x xm; simp only [Finset.mem_insert,Finset.mem_singleton] at xm
    rcases xm with rfl|rfl
    · exact ta (Finset.mem_filter.mp pm).1
    · exact ta (Finset.mem_filter.mp qm).1
  have opp : A⊆sameColor (!(!c)):=by simpa only [Bool.not_not] using ap
  have test:=Density.windowsChecked (10,10,15,1) (by decide)
  have tail:=Density.tailBound bp opp (t:=1) (by rwa [bb,aa,symmetric B A,e])
  have part:=Finset.sum_le_sum_of_subset (f:=fun v=>degree B v-2) sub
  simp only [Finset.sum_pair ne] at part
  change (∑v∈A,(degree B v-2))≤1 at tail
  omega
end Cached8101.Cross.Packing
#print axioms Cached8101.Cross.Packing.atMostOneTriple
