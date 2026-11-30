import PEqualNP.Research.L_meta_8101.L_meta_8101_P8PaletteCells
namespace Cached8101.Cross
attribute [local irreducible] near
set_option maxHeartbeats 800000

/-- Integer tangent to the ordered-pair cost of a label class. Its first two clear untagged members each contribute a further h. -/
theorem boxSlope (h t u : Nat) :
    2*h*t+h*min 2 u≤t*(t-1)+u*t+h*(h+1) := by
  cases t with
  | zero =>
    simp only [Nat.mul_zero,Nat.zero_mul,Nat.zero_add]
    by_cases z : h=0
    · simp [z]
    · exact Nat.mul_le_mul_left h (le_trans (min_le_left _ _) (by omega))
  | succ t =>
    have mix (a b : Nat) : 2*a*b≤a*a+b*b:=by
      rcases le_total a b with l|l
      · obtain ⟨w,hb⟩:=Nat.exists_eq_add_of_le l
        subst b; nlinarith [Nat.zero_le (w*w)]
      · obtain ⟨w,ha⟩:=Nat.exists_eq_add_of_le l
        subst a; nlinarith [Nat.zero_le (w*w)]
    have intStep (x y : Nat) : 2*x*y+y≤x*x+x+y*y := by
      rcases le_or_gt y x with l|l
      · have q:=mix x y; omega
      · obtain ⟨w,hy⟩:=Nat.exists_eq_add_of_le (show x+1≤y by omega)
        subst y; nlinarith [Nat.zero_le (w*w)]
    have base:=intStep h (t+1)
    have dual:=intStep (t+1) h
    have one:=mix h (t+1)
    simp only [Nat.succ_sub_one]
    rcases u with _|u
    · simp; nlinarith only [base]
    · cases u with
      | zero => simp; nlinarith only [one]
      | succ u =>
        rw [Nat.min_eq_left (show 2≤u+2 by omega)]
        nlinarith only [dual,Nat.zero_le (u*(t+1))]

namespace Palette
variable {n} {A T B M : Finset V}
theorem clearEnergy (D : Palette n A T B M) (h : Nat) :
    2*h*(clearOf T (B \ M)).card+h*min 2 (clearOf (A \ T) (B \ M)).card≤
      edges (clearOf T (B \ M)) M+edges (clearOf (A \ T) (B \ M)) M+h*(h+1)*n := by
  classical
  let X:=clearOf T (B \ M)
  let Y:=clearOf (A \ T) (B \ M)
  let x (j : Fin n):=(D.a j).card
  let y (j : Fin n):=(D.b j).card
  have bound (j : Fin n) : 2*h*x j+h*min 2 (y j)≤edges (D.a j) M+edges (D.b j) M+h*(h+1) := by
    have a:=Finset.card_le_card (D.aSub j)
    have b:=(D.block j).tightCost
    have xz:=Nat.mul_le_mul_left (x j) (Nat.sub_le_sub_right a 1)
    have yz:=Nat.mul_le_mul_left (y j) a
    apply (boxSlope h (x j) (y j)).trans
    change x j*(x j-1)+y j*x j+_≤_
    exact Nat.add_le_add_right (Nat.add_le_add (xz.trans b.1) (yz.trans b.2)) _
  have total:=Finset.sum_le_sum (s:=Finset.univ) (fun j _ => bound j)
  rw [Finset.sum_add_distrib,←Finset.mul_sum,←Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul] at total
  have xsum : (∑j,x j)=X.card:=fiberCard _ _
  have ysum : (∑j,y j)=Y.card:=fiberCard _ _
  have zsum : min 2 Y.card≤∑j,min 2 (y j) := by
    by_cases big : ∃j,2≤y j
    · obtain ⟨j,large⟩:=big
      have one:=Finset.single_le_sum (f:=fun i => min 2 (y i)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
      rw [min_eq_left large] at one; exact (min_le_left _ _).trans one
    · push Not at big
      have sm : ∀j,min 2 (y j)=y j:=fun j => min_eq_right (by have h:=big j; omega)
      simp_rw [sm]; rw [ysum]; exact min_le_right _ _
  have xe : (∑j,edges (D.a j) M)=edges X M:=fiberEdges _ _ _
  have ye : (∑j,edges (D.b j) M)=edges Y M:=fiberEdges _ _ _
  rw [xsum,xe,ye,Nat.mul_comm n] at total
  have lo:=Nat.mul_le_mul_left h zsum
  change 2*h*X.card+h*min 2 Y.card≤edges X M+edges Y M+h*(h+1)*n
  omega
end Palette
end Cached8101.Cross
#print axioms Cached8101.Cross.Palette.clearEnergy
