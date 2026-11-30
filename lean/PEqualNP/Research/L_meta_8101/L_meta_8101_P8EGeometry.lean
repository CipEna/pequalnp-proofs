import PEqualNP.Research.L_meta_8101.L_meta_8101_P8ECharts
import PEqualNP.Research.L_meta_8101.L_meta_8101_P8Index
namespace Cached8101.Cross.Eight.Frame
open Cached8101.CutEight (N G Arc)
variable {K : Candidate} {f : V→OperandId 20} {c : Bool}
attribute [local irreducible] near
theorem room (J : Frame K f c) {g : G} (fits : J.realize g)
    {A B : Finset V} (ap : ∀i,J.p i∈A) (bp : ∀j,J.m j∈B) : g.card≤edges A B := by
  have sub : g.image J.embed⊆incidentPairs A B := by
    intro e em
    obtain ⟨z,zm,rfl⟩:=Finset.mem_image.mp em
    exact Finset.mem_biUnion.mpr ⟨_,bp z.2,Finset.mem_image.mpr ⟨_,Finset.mem_filter.mpr ⟨ap z.1,fits z zm⟩,rfl⟩⟩
  simpa only [Finset.card_image_of_injective _ J.inj,pairsCard] using Finset.card_le_card sub

theorem rowCount (J : Frame K f c) {g : G} (fits : J.realize g)
    {B : Finset V} (bp : ∀j,J.m j∈B) (i : N) :
    (g.filter (fun z => z.1=i)).card≤degree B (J.p i) := by
  let S:=g.filter fun z => z.1=i
  let y (z : Arc):=J.m z.2
  have one : Set.InjOn y ↑S := by
    intro v vm w wm eq
    obtain ⟨_,vi⟩:=Finset.mem_filter.mp vm
    obtain ⟨_,wi⟩:=Finset.mem_filter.mp wm
    exact Prod.ext (vi.trans wi.symm) (J.m.injective eq)
  have sub : S.image y⊆B.filter (fun z => z∈near (J.p i)) := by
    intro z zm
    obtain ⟨a,am,rfl⟩:=Finset.mem_image.mp zm
    obtain ⟨ag,ai⟩:=Finset.mem_filter.mp am
    exact Finset.mem_filter.mpr ⟨bp _,ai ▸ near_mem.mpr (near_mem.mp (fits a ag)).symm⟩
  simpa only [Finset.card_image_of_injOn one,degree] using Finset.card_le_card sub

theorem colCount (J : Frame K f c) {g : G} (fits : J.realize g)
    {A : Finset V} (ap : ∀j,J.p j∈A) (i : N) :
    (g.filter (fun z => z.2=i)).card≤degree A (J.m i) := by
  let S:=g.filter fun z => z.2=i
  let y (z : Arc):=J.p z.1
  have one : Set.InjOn y ↑S := by
    intro v vm w wm eq
    obtain ⟨_,vi⟩:=Finset.mem_filter.mp vm
    obtain ⟨_,wi⟩:=Finset.mem_filter.mp wm
    exact Prod.ext (J.p.injective eq) (vi.trans wi.symm)
  have sub : S.image y⊆A.filter (fun z => z∈near (J.m i)) := by
    intro z zm
    obtain ⟨a,am,rfl⟩:=Finset.mem_image.mp zm
    obtain ⟨ag,ai⟩:=Finset.mem_filter.mp am
    exact Finset.mem_filter.mpr ⟨ap _,ai ▸ fits a ag⟩
  simpa only [Finset.card_image_of_injOn one,degree] using Finset.card_le_card sub

theorem noSquare (J : Frame K f c) {g : G} (fits : J.realize g) (i k j l : N) (ik : i≠k) (jl : j≠l)
    (a : (i,j)∈g) (b : (i,l)∈g) (d : (k,j)∈g) (e : (k,l)∈g) : False := by
  have ne : J.m j≠J.m l := fun h => jl (J.m.injective h)
  have t:=commonSmall _ _ ne
  have same:=Finset.card_le_one.mp t _ (Finset.mem_inter.mpr ⟨fits _ a,fits _ b⟩) _ (Finset.mem_inter.mpr ⟨fits _ d,fits _ e⟩)
  exact ik (J.p.injective same)
end Cached8101.Cross.Eight.Frame
#print axioms Cached8101.Cross.Eight.Frame.room
