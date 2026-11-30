import PEqualNP.Research.L_meta_8101.L_meta_8101_SevenAvailability
import PEqualNP.Research.L_meta_8101.L_meta_8101_TwelveBoundaryCheckpoint

namespace Cached8101.SevenCore

structure Embedding where
  point : Fin 7 ↪ V
  line : Fin 7 ↪ V
  cp : ∀ p, color (point p) = true
  cl : ∀ l, color (line l) = false

def Embedding.vertex (e : Embedding) (d : Bool) (v : Fin 7) := if d then e.line v else e.point v

def bare (e : Embedding) (pc lc : Fin 3 → Fin 7 → Prop) : Model where
  edge := fun p l => plane.Adj (e.point p) (e.line l)
  pc := pc
  lc := lc

/-- Every operand intersecting these fourteen vertices agrees on the fourteen
vertices with one of the twelve patterns. Repeated and empty operands are allowed. -/
def HasPatterns {n} (A B : Fin n → Finset V) (e : Embedding)
    (pc lc : Fin 3 → Fin 7 → Prop) : Prop :=
  ∀ i : OperandId n, (∃ d v, e.vertex d v ∈ vertices A B i) → ∃ s : Fin 12,
    ∀ d v, e.vertex d v ∈ vertices A B i ↔ side (bare e pc lc) s d v

theorem inPencil (e : Embedding) (pc lc : Fin 3 → Fin 7 → Prop) (c : Bool) (t : Fin 7)
    (d : Bool) (v : Fin 7) :
    e.vertex d v ∈ nearCover (e.vertex c t) ↔ inside (bare e pc lc) c t d v := by
  have same {x y : V} (h : color x = color y) : ¬plane.Adj x y := fun a => colorsDiffer a h
  cases c <;> cases d
  · simp [Embedding.vertex,mem_nearCover,inside,Model.inc,e.cp,same ((e.cp t).trans (e.cp v).symm)]
  · simp [Embedding.vertex,mem_nearCover,inside,Model.inc,e.cp,e.cl,bare]
  · simp [Embedding.vertex,mem_nearCover,inside,Model.inc,e.cp,e.cl,bare,SimpleGraph.adj_comm]
  · simp [Embedding.vertex,mem_nearCover,inside,e.cl,same ((e.cl t).trans (e.cl v).symm)]


theorem patternGivesQueries {n} {A B : Fin n → Finset V} (hr : RepresentsCovers A B)
    (e : Embedding) (pc lc : Fin 3 → Fin 7 → Prop) (hpat : HasPatterns A B e pc lc) :
    QueryConditions (bare e pc lc) := by
  constructor
  · intro p q l r np nl apl aql apr aqr
    apply (e.line.injective.ne nl)
    apply Finset.card_le_one.mp (commonSmall (e.point p) (e.point q) (e.point.injective.ne np))
    · exact Finset.mem_inter.mpr ⟨near_mem.mpr apl,near_mem.mpr aql⟩
    · exact Finset.mem_inter.mpr ⟨near_mem.mpr apr,near_mem.mpr aqr⟩
  · intro d t p tp
    have h : inside (bare e pc lc) d t d p := by simp [inside,Ne.symm tp]
    have target := (inPencil e pc lc d t d p).mpr h
    obtain ⟨i,hi,sub⟩ := mem_realized hr (nearCovers _) (nearMinimal _) target
    have hit := mem_positions.mp hi
    obtain ⟨s,shape⟩ := hpat i ⟨d,p,hit⟩
    apply availableSupplies ((shape d p).mp hit)
    intro d' v hv
    exact (inPencil e pc lc d t d' v).mp (sub ((shape d' v).mpr hv))

end Cached8101.SevenCore

#print axioms Cached8101.SevenCore.patternGivesQueries
