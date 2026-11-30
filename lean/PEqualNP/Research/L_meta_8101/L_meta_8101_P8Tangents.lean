import PEqualNP.Research.L_meta_8101.L_meta_8101_P8Unital
namespace Cached8101.Cross
attribute [local irreducible] near
set_option maxHeartbeats 500000

structure Tangents (A B : Finset V) where
  t : V→V
  inside : ∀p∈A,t p∈B
  inc : ∀p∈A,p∈near (t p)
  deg : ∀p∈A,degree A (t p)=1
  uniq : ∀p∈A,∀y∈B,degree A y=1 → p∈near y → t p=y
  inj : Set.InjOn t ↑A

theorem actualTangents {A B : Finset V} {c} (ap : A⊆sameColor c) (bp : B⊆sameColor (!c))
    (a : A.card=9) (b : B.card=10) (e : edges A B=12) : Nonempty (Tangents A B) := by
  classical
  obtain ⟨prof,one⟩:=twelvePencils ap bp a b e
  let L:=B.filter fun y => degree A y=1
  have comp : B \ L=B.filter (fun y => degree A y=3) := by
    ext y
    constructor
    · intro h
      obtain ⟨ym,n⟩:=Finset.mem_sdiff.mp h
      exact Finset.mem_filter.mpr ⟨ym,(prof y (bp ym)).resolve_left (fun hj => n (Finset.mem_filter.mpr ⟨ym,hj⟩))⟩
    · intro h
      obtain ⟨ym,d⟩:=Finset.mem_filter.mp h
      exact Finset.mem_sdiff.mpr ⟨ym,fun t => by have v:= (Finset.mem_filter.mp t).2; change degree A y=1 at v; omega⟩
  have n:=Finset.card_sdiff_add_card_eq_card (show L⊆B from Finset.filter_subset _ _)
  rw [comp] at n
  change frequency A B 3+L.card=B.card at n
  have count : L.card=9 := by omega
  let Q (x : V) := (near x).filter fun y => degree A y=1
  have ex (x : V) : ∃y,x∈A → y∈Q x := by
    by_cases xm : x∈A
    · have card : (Q x).card=1:=oneTangent ap a prof xm
      obtain ⟨y,ym⟩:=Finset.card_pos.mp (show 0<(Q x).card by omega)
      exact ⟨y,fun _ => ym⟩
    · exact ⟨x,fun h => (xm h).elim⟩
  choose t hit using ex
  have uq (x) (xm : x∈A) (y) (qy : y∈Q x) : t x=y :=
    Finset.card_le_one.mp (oneTangent ap a prof xm).le _ (hit x xm) _ qy
  have sub : L⊆A.image t := by
    intro y ym
    have d:= (Finset.mem_filter.mp ym).2
    obtain ⟨x,xm⟩:=Finset.card_pos.mp (show 0<(A.filter fun x => x∈near y).card by change degree A y=1 at d; change 0<degree A y; omega)
    obtain ⟨xa,xy⟩:=Finset.mem_filter.mp xm
    exact Finset.mem_image.mpr ⟨x,xa,uq x xa y (Finset.mem_filter.mpr ⟨near_mem.mpr (near_mem.mp xy).symm,d⟩)⟩
  have eq : L=A.image t:=Finset.eq_of_subset_of_card_le sub (Finset.card_image_le.trans (by omega))
  refine ⟨⟨t,fun p pm => (Finset.mem_filter.mp (show t p∈L from eq ▸ Finset.mem_image_of_mem t pm)).1,
    fun p pm => near_mem.mpr (near_mem.mp (Finset.mem_filter.mp (hit p pm)).1).symm,
    fun p pm => (Finset.mem_filter.mp (hit p pm)).2,
    fun p pm y _ d py => uq p pm y (Finset.mem_filter.mpr ⟨near_mem.mpr (near_mem.mp py).symm,d⟩),?_⟩⟩
  intro p pm q qm same
  have d : (A.filter (fun x => x∈near (t p))).card=1 := (Finset.mem_filter.mp (hit p pm)).2
  exact Finset.card_le_one.mp d.le _ (Finset.mem_filter.mpr ⟨pm,near_mem.mpr (near_mem.mp (Finset.mem_filter.mp (hit p pm)).1).symm⟩) _
    (Finset.mem_filter.mpr ⟨qm,same ▸ near_mem.mpr (near_mem.mp (Finset.mem_filter.mp (hit q qm)).1).symm⟩)
end Cached8101.Cross
#print axioms Cached8101.Cross.actualTangents
