import PEqualNP.Research.L_meta_8101.L_meta_8101_P8Finite
import PEqualNP.Research.L_meta_8101.L_meta_8101_P8Reciprocal
namespace Cached8101.Cross
open SixCore (core coreMem taggedInCore)
open Cached8101.CutNine (N Arc G)
attribute [local irreducible] near core vertices pureSigns
set_option maxHeartbeats 650000
def incidentPairs (A B : Finset V) := B.biUnion fun y =>
  (A.filter (fun x => x∈near y)).image (fun x => (x,y))
theorem pairsCard (A B : Finset V) : (incidentPairs A B).card=edges A B := by
  classical
  have dis : (B : Set V).PairwiseDisjoint (fun y => (A.filter (fun x => x∈near y)).image (fun x => (x,y))) := by
    intro y _ z _ ne
    apply Finset.disjoint_left.mpr
    intro p hp hq
    obtain ⟨x,_,rfl⟩:=Finset.mem_image.mp hp
    obtain ⟨_,_,e⟩:=Finset.mem_image.mp hq
    exact ne (congrArg Prod.snd e).symm
  rw [incidentPairs,Finset.card_biUnion dis]
  exact Finset.sum_congr rfl (fun y _ => Finset.card_image_of_injective _ (fun _ _ h => Prod.mk.inj h |>.1))
theorem singleShore (K : Candidate) {f : V→OperandId 20} {c I} (C : Chart f c I)
    (ho : ∀v,Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f) {L : Finset V}
    (li : L⊆I) (ind : ∀i∈L,∀j∈L,¬C.recip i j)
    (a : (core K.A K.B (!c)).card=9) (k : (paired f).card=9) : L.card≤6 := by
  obtain ⟨S,ss,sz,_⟩:=C.demands K ho pref li (Finset.empty_subset I) ind (by simp)
  have us:=unpairedSize K ho pref c
  have em := Finset.card_eq_zero.mp (show (unpairedVertices K f c).card=0 by omega)
  have ue : unpairedCoreSigns K f c=∅ := by
    change (unpairedVertices K f c).image f=∅
    rw [em,Finset.image_empty]
  rw [ue,Finset.union_empty] at ss
  obtain ⟨p,pm⟩:=Finset.card_pos.mp (show 0<(core K.A K.B (!c)).card by omega)
  obtain ⟨s,sm,_⟩:=corePureSign K ho pm
  have pp:=Finset.card_pos.mpr (show (pureSigns K f (!c)).Nonempty from ⟨s,sm⟩)
  have fc:=freePartition K f c
  have h : (unusedSigns f).card+2=(paired f).card := by unfold unusedSigns; exact sharedUnusedCount ho
  have cap:=Finset.card_le_card ss
  omega

structure Index {f : V→OperandId 20} {c I} (C : Chart f c I) where
  v : N↪V
  inside : ∀i,v i∈I
namespace Index
variable {f : V→OperandId 20} {c I} {C : Chart f c I}
def realize (J : Index C) (g : G) := ∀z∈g,C.arc (J.v z.1) (J.v z.2)
def possible (C : Chart f c I) (g : G) := ∃J : Index C,J.realize g
def embed (J : Index C) (z : Arc) := (C.p (J.v z.1),C.m (J.v z.2))
theorem inj (J : Index C) : Function.Injective J.embed := by
  intro z w e
  exact Prod.ext (J.v.injective (C.injP (J.inside _) (J.inside _) (congrArg Prod.fst e)))
    (J.v.injective (C.injM (J.inside _) (J.inside _) (congrArg Prod.snd e)))
theorem room (J : Index C) {g : G} (fits : J.realize g)
    {A B : Finset V} (ap : ∀i,C.p (J.v i)∈A) (bp : ∀j,C.m (J.v j)∈B) : g.card≤edges A B := by
  have sub : g.image J.embed⊆incidentPairs A B := by
    intro e em
    obtain ⟨z,zm,rfl⟩:=Finset.mem_image.mp em
    exact Finset.mem_biUnion.mpr ⟨_,bp z.2,Finset.mem_image.mpr ⟨_,Finset.mem_filter.mpr ⟨ap z.1,fits z zm⟩,rfl⟩⟩
  simpa only [Finset.card_image_of_injective _ J.inj,pairsCard] using Finset.card_le_card sub

theorem rowCount (J : Index C) {g : G} (fits : J.realize g)
    {B : Finset V} (bp : ∀j,C.m (J.v j)∈B) (i : N) :
    (g.filter (fun z => z.1=i)).card≤degree B (C.p (J.v i)) := by
  let S:=g.filter fun z => z.1=i
  let y (z : Arc):=C.m (J.v z.2)
  have one : Set.InjOn y ↑S := by
    intro v vm w wm eq
    obtain ⟨_,vi⟩:=Finset.mem_filter.mp vm
    obtain ⟨_,wi⟩:=Finset.mem_filter.mp wm
    exact Prod.ext (vi.trans wi.symm) (J.v.injective (C.injM (J.inside _) (J.inside _) eq))
  have sub : S.image y⊆B.filter (fun z => z∈near (C.p (J.v i))) := by
    intro z zm
    obtain ⟨a,am,rfl⟩:=Finset.mem_image.mp zm
    obtain ⟨ag,ai⟩:=Finset.mem_filter.mp am
    exact Finset.mem_filter.mpr ⟨bp _,ai ▸ near_mem.mpr (near_mem.mp (fits a ag)).symm⟩
  simpa only [Finset.card_image_of_injOn one,degree] using Finset.card_le_card sub

theorem colCount (J : Index C) {g : G} (fits : J.realize g)
    {A : Finset V} (ap : ∀j,C.p (J.v j)∈A) (i : N) :
    (g.filter (fun z => z.2=i)).card≤degree A (C.m (J.v i)) := by
  let S:=g.filter fun z => z.2=i
  let y (z : Arc):=C.p (J.v z.1)
  have one : Set.InjOn y ↑S := by
    intro v vm w wm eq
    obtain ⟨_,vi⟩:=Finset.mem_filter.mp vm
    obtain ⟨_,wi⟩:=Finset.mem_filter.mp wm
    exact Prod.ext (J.v.injective (C.injP (J.inside _) (J.inside _) eq)) (vi.trans wi.symm)
  have sub : S.image y⊆A.filter (fun z => z∈near (C.m (J.v i))) := by
    intro z zm
    obtain ⟨a,am,rfl⟩:=Finset.mem_image.mp zm
    obtain ⟨ag,ai⟩:=Finset.mem_filter.mp am
    exact Finset.mem_filter.mpr ⟨ap _,ai ▸ fits a ag⟩
  simpa only [Finset.card_image_of_injOn one,degree] using Finset.card_le_card sub

theorem noSquare (J : Index C) {g : G} (fits : J.realize g) (i k j l : N) (ik : i≠k) (jl : j≠l)
    (a : (i,j)∈g) (b : (i,l)∈g) (d : (k,j)∈g) (e : (k,l)∈g) : False := by
  have ne : C.m (J.v j)≠C.m (J.v l) := fun h => jl (J.v.injective (C.injM (J.inside _) (J.inside _) h))
  have t:=commonSmall _ _ ne
  have same:=Finset.card_le_one.mp t _ (Finset.mem_inter.mpr ⟨fits _ a,fits _ b⟩) _ (Finset.mem_inter.mpr ⟨fits _ d,fits _ e⟩)
  exact ik (J.v.injective (C.injP (J.inside _) (J.inside _) same))
end Index
end Cached8101.Cross
#print axioms Cached8101.Cross.Index.room
#print axioms Cached8101.Cross.Index.noSquare
