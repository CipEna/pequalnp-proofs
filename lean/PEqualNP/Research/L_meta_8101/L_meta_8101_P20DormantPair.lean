import PEqualNP.Research.L_meta_8101.L_meta_8101_P20CrowdedPure
import PEqualNP.Research.L_meta_8101.L_meta_8101_P18Obligations
import PEqualNP.Research.L_meta_8101.L_meta_8101_P10Refinement
namespace Cached8101.Cross.BlockBudget.Owners20
open SixCore (core coreMem)
open ProfileRoute (h v)
attribute [local irreducible] vertices near pureSigns core
set_option maxHeartbeats 1400000

theorem threeEnergy {a b c:Nat} (ha:a≤3) (hb:b≤3) (hc:c≤3) (total:a+b+c=8):
    14≤a*(a-1)+b*(b-1)+c*(c-1):=by
  exact (by decide +kernel : ∀a b c:Fin 4,a.val+b.val+c.val=8 →
    14≤a.val*(a.val-1)+b.val*(b.val-1)+c.val*(c.val-1))
    ⟨_,by omega⟩ ⟨_,by omega⟩ ⟨_,by omega⟩ total

/-- A dormant pure backup covering the fringe must be expensive. With three active
groups serving eight primaries, every opposite tagged column is already saturated. -/
theorem dormantPair {K f c q r s j m} (R:ProfileRoute K f c) (ho:∀u,Owns K.A K.B u (f u))
    (pref:PrefersSingles K.A K.B f) (k:(paired f).card=8)
    (sj:s≠j) (pure:pureSigns K f c={s,j}) (mix:mixed K f c={m})
    (qu:q∈fringe K f c) (ru:fringe K f (!c)={r}) (qs:q∈vertices K.A K.B s)
    (z:(actual K f c).z=14) (off:(actual K f c).x=0) (across:(actual K f c).y≤2):
    h K f (!c) (f q)=0:=by
  classical
  let H:=h K f c;let Vv:=v K f c;let n:=R.n
  have X:unpairedCoreSigns K f c={f r}:=by change (fringe K f (!c)).image f=_;rw [ru,Finset.image_singleton]
  have parts (g:OperandId 20→Nat):(∑i∈labelsAll K f c,g i)=g s+g j+g m+g (f r):=by
    rw [sumParts,pure,mix,X];simp [sj,Nat.add_assoc]
  have ns:=R.toPacking.groupSum
  change (∑i∈labelsAll K f c,n i)=(tagged f c).card at ns
  rw [parts,taggedCount ho,k] at ns
  have en:=R.totalCharges.1
  change (∑i∈labelsAll K f c,n i*(H i-1))≤(actual K f c).z at en
  rw [parts,z] at en
  have ex:=R.totalCharges.2
  change (∑i∈labelsAll K f c,n i*Vv i)≤(actual K f c).x at ex
  rw [parts,off] at ex
  have qv:0<Vv s:=Finset.card_pos.mpr ⟨q,Finset.mem_inter.mpr ⟨qu,qs⟩⟩
  have zero:n s=0:=by
    have eq:n s*Vv s=0:=by omega
    exact (Nat.mul_eq_zero.mp eq).resolve_right (Nat.ne_of_gt qv)
  have caps (i):n i≤3:=R.toPacking.groupCapThree i
  have a:=caps j;have b:=caps m;have d:=caps (f r)
  have sum:n j+n m+n (f r)=8:=by omega
  have many:n j≥2 ∧ n m≥2 ∧ n (f r)≥2:=by omega
  have small (i) (two:2≤n i):H i≤3:=(Nat.le_add_right _ _).trans
    ((R.holdBounds ho pref (d:=5) (fun y _=>maxDegree _ y) i).2.2.2 two)
  have positive (i) (held:q∈vertices K.A K.B i):0<Vv i:=
    Finset.card_pos.mpr ⟨q,Finset.mem_inter.mpr ⟨qu,held⟩⟩
  have blocked (i) (live:0<n i) (cost:n i*Vv i=0):q∉vertices K.A K.B i:=by
    intro held;exact (Nat.ne_of_gt (Nat.mul_pos live (positive i held))) cost
  have qj:q∉vertices K.A K.B j:=blocked j (by omega) (by omega)
  have qm:q∉vertices K.A K.B m:=blocked m (by omega) (by omega)
  have big:5≤H s:=by
    have needs:=(pureNeeds K ho pref c).1
    rw [taggedCount ho,k,pure] at needs
    simp only [Finset.sum_insert (by simpa using sj : s∉({j}:Finset _)),Finset.sum_singleton] at needs
    change 8≤H s+H j at needs;have cap:=small j many.1;omega
  have energy:=threeEnergy a b d sum
  have term (i):n i*(n i-1)≤n i*(H i-1):=Nat.mul_le_mul_left _ (Nat.sub_le_sub_right
    (R.holdBounds ho pref (d:=5) (fun y _=>maxDegree _ y) i).1 _)
  have tj:=term j;have tm:=term m;have tr:=term (f r)
  have sat:(∑i∈labelsAll K f c,n i*(H i-1))=edges (tagged f c) (tagged f (!c)):=by
    change _=(actual K f c).z;rw [parts,z];omega
  have column (y) (yt:y∈tagged f (!c)):degree (tagged f c) y≤2:=by
    have onto:(tagged f c).image R.toPacking.mate=tagged f (!c):=Finset.eq_of_subset_of_card_le
      (Finset.image_subset_iff.mpr R.toPacking.mates) (by rw [Finset.card_image_of_injOn R.toPacking.unique,taggedCount ho,taggedCount ho])
    obtain ⟨p,pt,rfl⟩:=Finset.mem_image.mp (onto.symm ▸ yt)
    let i:=R.toPacking.label p
    have primary:0<n i:=Finset.card_pos.mpr ⟨p,Finset.mem_filter.mpr ⟨pt,rfl⟩⟩
    have li:i∈labelsAll K f c:=R.toPacking.labels p pt
    have opts:i=s ∨ i=j ∨ i=m ∨ i=f r:=by
      rcases Finset.mem_union.mp li with free|owned
      · exact (Fringe18.freeThree pure mix free).imp_right (fun t=>t.imp_right Or.inl)
      · rw [X] at owned;exact Or.inr (Or.inr (Or.inr (Finset.mem_singleton.mp owned)))
    have bound:H i≤3:=by
      rcases opts with same|same|same|same
      · rw [same,zero] at primary;omega
      · rw [same];exact small _ many.1
      · rw [same];exact small _ many.2.1
      · rw [same];exact small _ many.2.2
    rw [R.saturatedDegree sat pt];change H i-1≤2;omega
  by_contra! nope
  obtain ⟨y,ym⟩:=Finset.card_pos.mp (Nat.pos_of_ne_zero nope)
  obtain ⟨yt,yh⟩:=Finset.mem_inter.mp ym
  have pr:=singletonPrice ho pref qu yt yh (s:=s) (by
    intro i elig _
    obtain ⟨free,held,_⟩:=Finset.mem_filter.mp elig
    rcases Fringe18.freeThree pure mix free with ok|ok|ok
    · exact ok
    · exact (qj (ok ▸ held)).elim
    · exact (qm (ok ▸ held)).elim)
  have col:=column y yt
  change H s≤_ at pr;omega
end Cached8101.Cross.BlockBudget.Owners20
#print axioms Cached8101.Cross.BlockBudget.Owners20.dormantPair
