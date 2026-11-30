import PEqualNP.Research.L_meta_8101.L_meta_8101_P12DegreeScores
namespace Cached8101.Cross
attribute [local irreducible] near
set_option maxHeartbeats 1200000
noncomputable def incidenceSet (X Y:Finset V):Finset (V×V):=
  Y.biUnion fun l=>(X.filter fun p=>p∈near l) ×ˢ {l}
theorem memInc {X Y:Finset V} {p l:V}: (p,l)∈incidenceSet X Y ↔ p∈X ∧ l∈Y ∧ p∈near l:=by
  simp [incidenceSet,and_assoc,and_left_comm,and_comm]
theorem incidenceCount (X Y:Finset V):(incidenceSet X Y).card=edges X Y:=by
  classical
  unfold incidenceSet edges
  rw [Finset.card_biUnion]
  · simp [degree]
  · intro i _ j _ ne
    apply Finset.disjoint_left.mpr
    rintro ⟨u,v⟩ m n
    exact ne ((Finset.mem_singleton.mp (Finset.mem_product.mp m).2).symm.trans (Finset.mem_singleton.mp (Finset.mem_product.mp n).2))
namespace Assigned
variable {T M J} (D:Assigned T M J)
noncomputable def wires:Finset (V×V):=
  D.C.biUnion fun p=>({p}:Finset V) ×ˢ (((D.group (D.lab p)).erase p).image D.mate)
theorem hasWire {p l}:(p,l)∈D.wires ↔ p∈D.C ∧ ∃q∈T,D.lab q=D.lab p ∧ q≠p ∧ D.mate q=l:=by
  classical
  constructor
  · rintro w
    obtain ⟨i,ic,ip⟩:=Finset.mem_biUnion.mp w
    obtain ⟨pi,il⟩:=Finset.mem_product.mp ip
    obtain rfl:=Finset.mem_singleton.mp pi
    obtain ⟨q,qm,rfl⟩:=Finset.mem_image.mp il
    obtain ⟨ne,qg⟩:=Finset.mem_erase.mp qm
    obtain ⟨qt,ql⟩:=Finset.mem_filter.mp qg
    exact ⟨ic,q,qt,ql,ne,rfl⟩
  · rintro ⟨pc,q,qt,ql,ne,rfl⟩
    exact Finset.mem_biUnion.mpr ⟨p,pc,Finset.mem_product.mpr ⟨Finset.mem_singleton_self _,Finset.mem_image.mpr ⟨q,
      Finset.mem_erase.mpr ⟨ne,Finset.mem_filter.mpr ⟨qt,ql⟩⟩,rfl⟩⟩⟩
theorem wireEdge {p l} (w:(p,l)∈D.wires): (p,l)∈incidenceSet T M:=by
  obtain ⟨pc,q,qt,ql,ne,rfl⟩:=D.hasWire.mp w
  have lm:D.mate q∈M:=D.onto.le (Finset.mem_image.mpr ⟨q,qt,rfl⟩)
  exact memInc.mpr ⟨D.clean pc,lm,D.force p pc q qt ql.symm ne.symm⟩
theorem wireMass : D.wires.card=∑s∈J,mass (D.n s) (D.a s):=by
  classical
  have dis:(D.C:Set V).PairwiseDisjoint (fun p=>({p}:Finset V) ×ˢ (((D.group (D.lab p)).erase p).image D.mate)):=by
    intro i _ j _ ne;apply Finset.disjoint_left.mpr;rintro ⟨u,v⟩ m n
    exact ne ((Finset.mem_singleton.mp (Finset.mem_product.mp m).1).symm.trans (Finset.mem_singleton.mp (Finset.mem_product.mp n).1))
  have row (p) (pc:p∈D.C):((({p}:Finset V) ×ˢ (((D.group (D.lab p)).erase p).image D.mate))).card=D.rmin p:=by
    have pm:p∈D.group (D.lab p):=Finset.mem_filter.mpr ⟨D.clean pc,rfl⟩
    have size:=Finset.card_erase_add_one pm
    rw [Finset.card_product,Finset.card_singleton,Nat.one_mul,Finset.card_image_of_injOn (s:=(D.group (D.lab p)).erase p) (fun u um v vm=>D.inj (Finset.mem_filter.mp (Finset.mem_erase.mp um).2).1 (Finset.mem_filter.mp (Finset.mem_erase.mp vm).2).1)]
    simp only [rmin,pc,ite_true,n]
    omega
  have eq:∑p∈D.C,D.rmin p=∑p∈T,D.rmin p:=Finset.sum_subset D.clean (fun i _ h=>by simp [rmin,h])
  exact (Finset.card_biUnion dis).trans ((Finset.sum_congr rfl row).trans (eq.trans D.massRow))

noncomputable def restClear (s:OperandId 20):=D.C.filter fun p=>D.lab p≠s
theorem overlap {H} (E:Assigned M T H) {s t}
    (sa:∀p∈T,D.lab p=s → D.mate p∉E.C) (sb:∀l∈M,E.lab l=t → E.mate l∉D.C):
    D.wires.card+E.wires.card≤edges T M+edges (D.restClear s) (E.restClear t):=by
  classical
  let W:=E.wires.image Prod.swap
  have swap {p l:V}: (p,l)∈W ↔ (l,p)∈E.wires:=by
    constructor
    · intro w;obtain ⟨⟨v,u⟩,vu,eq⟩:=Finset.mem_image.mp w
      change (u,v)=(p,l) at eq;cases eq;exact vu
    · intro w;exact Finset.mem_image.mpr ⟨(l,p),w,rfl⟩
  have wc:W.card=E.wires.card:=Finset.card_image_of_injective _ (fun _ _ h=>congrArg Prod.swap h)
  have all:D.wires∪W⊆incidenceSet T M:=by
    rintro ⟨p,l⟩ mem
    rcases Finset.mem_union.mp mem with own|oth
    · exact D.wireEdge own
    · obtain ⟨lm,pt,edge⟩:=memInc.mp (E.wireEdge (swap.mp oth));exact memInc.mpr ⟨pt,lm,near_mem.mpr (near_mem.mp edge).symm⟩
  have sub:D.wires∩W⊆incidenceSet (D.restClear s) (E.restClear t):=by
    rintro ⟨p,l⟩ mem; obtain ⟨wp,wl⟩:=Finset.mem_inter.mp mem
    obtain ⟨pc,q,qt,ql,_,qm⟩:=D.hasWire.mp wp
    obtain ⟨lc,v,vt,vl,_,vm⟩:=E.hasWire.mp (swap.mp wl)
    exact memInc.mpr ⟨Finset.mem_filter.mpr ⟨pc,fun eq=>sa q qt (ql.trans eq) (qm ▸ lc)⟩,
      Finset.mem_filter.mpr ⟨lc,fun eq=>sb v vt (vl.trans eq) (vm ▸ pc)⟩,(memInc.mp (D.wireEdge wp)).2.2⟩
  have a:=Finset.card_le_card all; have b:=Finset.card_le_card sub
  rw [incidenceCount] at a b
  have pay:=Finset.card_union_add_card_inter D.wires W
  omega
end Assigned
end Cached8101.Cross
#print axioms Cached8101.Cross.Assigned.overlap

