import PEqualNP.Research.L_meta_8101.L_meta_8101_ElevenPeerIndex
namespace Cached8101.PeerSeven
open SixCore (core coreMem taggedInCore)
open Restricted
attribute [local irreducible] core vertices near
variable {K : Candidate} {f : V → OperandId 20} {c} {L : ElevenLoads K f c} {H : PeerPair K f c} (I : Indices K f c L H)
def vertex (i : M) : V := if h : i.val<7 then I.m ⟨i.val,h⟩ else (I.w ⟨i.val-7,by have := i.isLt; omega⟩).val
def label (i : A) : OperandId 20 := if h : i.val<4 then f (I.w ⟨i.val,h⟩).val else I.z ⟨i.val-4,by have := i.isLt; omega⟩
theorem vl (u : Fin 4) : vertex I (line u)=(I.w u).val := by fin_cases u <;> rfl
theorem lu (u : Fin 4) : label I (four u)=f (I.w u).val := by fin_cases u <;> rfl
theorem lz (z : Fin 2) : label I (free z)=I.z z := by fin_cases z <;> rfl
theorem vm (p : P) (h : p.val<7) : vertex I ⟨p.val,by omega⟩=I.m ⟨p.val,h⟩ := by simp only [vertex,dif_pos h]
theorem vinj (ho : ∀v,Owns K.A K.B v (f v)) : Function.Injective (vertex I) := by
  intro i j eq
  dsimp only [vertex] at eq
  split at eq <;> split at eq
  · rename_i hi hj
    have fe := (I.partner ⟨i.val,hi⟩).symm.trans ((congrArg f eq).trans (I.partner ⟨j.val,hj⟩))
    have pc (s) := (coreMem.mp (I.point s)).1
    have same := sameOwnerInjective ho ((pc _).trans (pc _).symm) fe
    exact Fin.ext (congrArg (fun x : P => x.val) (I.injP same))
  · exact ((Finset.mem_sdiff.mp (I.w _).property).2 (eq ▸ I.taggedM _)).elim
  · exact ((Finset.mem_sdiff.mp (I.w _).property).2 (eq.symm ▸ I.taggedM _)).elim
  · have e := congrArg Fin.val (I.w.injective (Subtype.ext eq))
    exact Fin.ext (by simp only at e; omega)
theorem linj (ho : ∀v,Owns K.A K.B v (f v)) : Function.Injective (label I) := by
  intro i j eq
  dsimp only [label] at eq
  split at eq <;> split at eq
  · have pc (s) := (coreMem.mp (Finset.mem_sdiff.mp (I.w s).property).1).1
    have e := sameOwnerInjective ho ((pc _).trans (pc _).symm) eq
    exact Fin.ext (congrArg (fun x : Fin 4 => x.val) (I.w.injective (Subtype.ext e)))
  · exact (memUnused.mp (I.unused _) _ eq).elim
  · exact (memUnused.mp (I.unused _) _ eq.symm).elim
  · have e := congrArg Fin.val (I.injZ eq)
    exact Fin.ext (by simp only at e; omega)
theorem labelNe (ho : ∀v,Owns K.A K.B v (f v)) {p : P} (hp : p.val<7) (i : A) :
    label I i≠f (I.p p) ∧ label I i≠L.frame.j := by
  dsimp only [label]
  split
  · rename_i h
    have outside := (Finset.mem_sdiff.mp (I.w ⟨i.val,h⟩).property).2
    have pc := (coreMem.mp (Finset.mem_sdiff.mp (I.w ⟨i.val,h⟩).property).1).1
    exact ⟨fun eq => outside (Finset.mem_filter.mpr ⟨mem_sameColor.mpr pc,eq ▸ (Finset.mem_filter.mp (I.taggedP p hp)).2⟩),
      memUnused.mp (Finset.mem_sdiff.mp L.frame.dest).1 _⟩
  · exact ⟨(memUnused.mp (I.unused _) _).symm,I.spareNe _⟩

def pull (p : P→V) (S : Finset V) := Finset.univ.filter fun i => p i∈S
theorem pullMem {p : P→V} {S : Finset V} {i} : i∈pull p S ↔ p i∈S := Finset.mem_filter.trans (by simp)
theorem pullCard {p : P→V} (inj : Function.Injective p) {S B : Finset V} (h : ∀ i∈pull p S,p i∈B) : (pull p S).card≤B.card := by
  have sub : (pull p S).image p ⊆ B := by intro w wm; obtain ⟨i,im,rfl⟩ := Finset.mem_image.mp wm; exact h i im
  simpa only [Finset.card_image_of_injective _ inj] using Finset.card_le_card sub
end Cached8101.PeerSeven
#print axioms Cached8101.PeerSeven.vinj
