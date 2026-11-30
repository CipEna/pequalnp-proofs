import PEqualNP.Research.L_meta_8101.L_meta_8101_P8GuardedCut
import PEqualNP.Research.L_meta_8101.L_meta_8101_P8Exterior
import PEqualNP.Research.L_meta_8101.L_meta_8101_P8EFinite
namespace Cached8101.Cross.Chart
open SixCore (core taggedInCore)
variable {f : V→OperandId 20} {c I}
theorem liveWith (K : Candidate) (C : Chart f c I)
    (ho : ∀v,Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f)
    {L : Finset V} (li : L⊆I) (ind : ∀i∈L,∀j∈L,¬C.recip i j)
    (E : Finset V) (es : E⊆sameColor (!c)) (miss : ∀i∈L,∀u∈E,C.p i∉near u) :
    L.card≤(liveLabels K f c).card+(unpairedVertices K f c \ E).card := by
  obtain ⟨S,sub,sz,all⟩:=C.demandsWith K ho pref li (Finset.empty_subset I) ind (by simp) E es miss
  have good : S⊆liveLabels K f c ∪ (unpairedVertices K f c \ E).image f := by
    intro s sm
    rcases Finset.mem_union.mp (sub sm) with fr|im
    · obtain ⟨i,im,hit⟩:=(all s sm).1
      exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨fr,fun h => Finset.disjoint_left.mp h hit (taggedInCore ho pref _ (C.taggedP i (li im)))⟩)
    · exact Finset.mem_union_right _ im
  have count:=(Finset.card_le_card good).trans (Finset.card_union_le _ _)
  have m : ((unpairedVertices K f c \ E).image f).card≤(unpairedVertices K f c \ E).card:=Finset.card_image_le
  omega
end Cached8101.Cross.Chart
namespace Cached8101.Cross.Eight
open SixCore (core coreMem taggedInCore)
open Cached8101.CutEight (N Arc G)
attribute [local irreducible] core near vertices
structure Frame (K : Candidate) (f : V→OperandId 20) (c : Bool) where
  p : N↪V
  m : N↪V
  ps : ∀i,p i∈core K.A K.B c
  ms : ∀i,m i∈core K.A K.B (!c)
  pt : ∀i,i≠8 → p i∈tagged f c
  mt : ∀i,i≠8 → m i∈tagged f (!c)
  eqOwner : ∀i,i≠8 → f (m i)=f (p i)
  extraP : unpairedVertices K f (!c)={p 8}
  extraM : unpairedVertices K f c={m 8}
def index (i : N) : V := i.castLE (by decide)
def label (q : V) : N := ⟨q.val%9,Nat.mod_lt _ (by decide)⟩
theorem inverseIndex : ∀i,label (index i)=i := by decide
theorem indexInj : Function.Injective index := Function.LeftInverse.injective inverseIndex
def tags : Finset V := (Finset.univ.erase (8:N)).image index
theorem tag {i} (ne : i≠8) : index i∈tags:=Finset.mem_image_of_mem _ (Finset.mem_erase.mpr ⟨ne,Finset.mem_univ _⟩)
theorem inTag {v} (h : v∈tags) : label v≠8 ∧ index (label v)=v := by
  obtain ⟨i,im,rfl⟩:=Finset.mem_image.mp h
  rw [inverseIndex]; exact ⟨(Finset.mem_erase.mp im).1,rfl⟩
variable {K : Candidate} {f : V→OperandId 20} {c : Bool}
namespace Frame
def chart (J : Frame K f c) : Chart f c tags where
  p:=J.p ∘ label
  m:=J.m ∘ label
  taggedP:=fun _ im => J.pt _ (inTag im).1
  taggedM:=fun _ im => J.mt _ (inTag im).1
  eqOwner:=fun _ im => J.eqOwner _ (inTag im).1
  injP:=fun _ im _ jm eq => (inTag im).2.symm.trans ((congrArg index (J.p.injective eq)).trans (inTag jm).2)
  injM:=fun _ im _ jm eq => (inTag im).2.symm.trans ((congrArg index (J.m.injective eq)).trans (inTag jm).2)
theorem pc (J : Frame K f c) (i) : J.chart.p (index i)=J.p i:=congrArg _ (inverseIndex i)
theorem mc (J : Frame K f c) (i) : J.chart.m (index i)=J.m i:=congrArg _ (inverseIndex i)
def realize (J : Frame K f c) (g : G) := ∀z∈g,J.p z.1∈near (J.m z.2)
def possible (K : Candidate) (f : V→OperandId 20) (c : Bool) (g : G) := ∃J : Frame K f c,J.realize g
def embed (J : Frame K f c) (z : Arc) := (J.p z.1,J.m z.2)
theorem inj (J : Frame K f c) : Function.Injective J.embed := fun _ _ e =>
  Prod.ext (J.p.injective (congrArg Prod.fst e)) (J.m.injective (congrArg Prod.snd e))
def rename (J : Frame K f c) (u : N→N) (uniq : Function.Injective u) (fix : u 8=8) : Frame K f c where
  p:=⟨J.p ∘ u,J.p.injective.comp uniq⟩
  m:=⟨J.m ∘ u,J.m.injective.comp uniq⟩
  ps:=fun _ => J.ps _
  ms:=fun _ => J.ms _
  pt:=fun _ ne => J.pt _ (fun e => ne (uniq (e.trans fix.symm)))
  mt:=fun _ ne => J.mt _ (fun e => ne (uniq (e.trans fix.symm)))
  eqOwner:=fun _ ne => J.eqOwner _ (fun e => ne (uniq (e.trans fix.symm)))
  extraP:=by simpa only [Function.Embedding.coeFn_mk,Function.comp_apply,fix] using J.extraP
  extraM:=by simpa only [Function.Embedding.coeFn_mk,Function.comp_apply,fix] using J.extraM
end Frame
end Cached8101.Cross.Eight
#print axioms Cached8101.Cross.Eight.Frame.chart

