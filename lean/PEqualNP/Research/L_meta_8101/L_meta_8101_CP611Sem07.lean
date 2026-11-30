import PEqualNP.Research.L_meta_8101.L_meta_8101_CP611Value
namespace Cached8101.CP611Trace
open CorePair
set_option linter.unusedVariables false
set_option maxRecDepth 8000
theorem rules21 {K : Candidate} {f : V → OperandId 20} {c : Bool} (J : Ordered K f c (⟨6,1,1⟩ : Shape)) (ho : ∀ v, Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f) : Input21 (value J) := by
  classical
  exact {
    c4627 := cutNNP (fun h0 h1 h2 => h2 (h0.2.2 3 (by decide) h1).symm)
    c4630 := cutNNP (fun h0 h1 h2 => h2 (h0.2.2 6 (by decide) h1).symm)
    c4631 := cutNP (fun h0 h1 => h1 h0.1)
    c4632 := cutNN (fun h0 h1 => h0.2.1 h1)
    c4636 := cutNNP (fun h0 h1 h2 => h2 (h0.2.2 3 (by decide) h1).symm)
    c4638 := cutNNP (fun h0 h1 h2 => h2 (h0.2.2 5 (by decide) h1).symm)
    c4639 := cutNNP (fun h0 h1 h2 => h2 (h0.2.2 6 (by decide) h1).symm)
    c4640 := cutNP (fun h0 h1 => h1 h0.1)
    c4641 := cutNN (fun h0 h1 => h0.2.1 h1)
    c4648 := cutNNP (fun h0 h1 h2 => h2 (h0.2.2 6 (by decide) h1).symm)
    c4649 := cutPPPPPP (fun h0 h1 h2 h3 h4 h5 => (row J.toIndex ho pref true 5 3 (by decide) (by decide) (by decide)).elim (fun h => h0 (tagOwn J.toIndex ho true 5 3 (by decide) h).symm) (fun ex => none1 (P := fun r => omitAt J.toIndex true 5 3 r) ex h1 h2 h3 h4 h5))
    c4650 := cutNP (fun h0 h1 => h1 h0.1)
    c4660 := cutNN (fun h0 h1 => h0.2.1 h1)
    c4668 := cutNP (fun h0 h1 => h1 h0.1)
    c4669 := cutNN (fun h0 h1 => h0.2.1 h1)
    c4672 := cutNNP (fun h0 h1 h2 => h2 (h0.2.2 2 (by decide) h1).symm)
    c4674 := cutNNP (fun h0 h1 h2 => h2 (h0.2.2 4 (by decide) h1).symm)
    c4676 := cutNNP (fun h0 h1 h2 => h2 (h0.2.2 6 (by decide) h1).symm)
    c4677 := cutNP (fun h0 h1 => h1 h0.1)
    c4683 := cutNNP (fun h0 h1 h2 => h2 (h0.2.2 4 (by decide) h1).symm)
    c4686 := cutNP (fun h0 h1 => h1 h0.1)
    c4687 := cutNN (fun h0 h1 => h0.2.1 h1)
    c4694 := cutNNP (fun h0 h1 h2 => h2 (h0.2.2 6 (by decide) h1).symm)
    c4695 := cutPPPPPP (fun h0 h1 h2 h3 h4 h5 => (row J.toIndex ho pref true 5 4 (by decide) (by decide) (by decide)).elim (fun h => h0 (tagOwn J.toIndex ho true 5 4 (by decide) h).symm) (fun ex => none1 (P := fun r => omitAt J.toIndex true 5 4 r) ex h1 h2 h3 h4 h5))
    c4696 := cutNP (fun h0 h1 => h1 h0.1)
    c4705 := cutNP (fun h0 h1 => h1 h0.1)
    c4706 := cutNN (fun h0 h1 => h0.2.1 h1)
    c4714 := cutNP (fun h0 h1 => h1 h0.1)
    c4715 := cutNN (fun h0 h1 => h0.2.1 h1)
    c4722 := cutNNP (fun h0 h1 h2 => h2 (h0.2.2 6 (by decide) h1).symm)
    c4723 := cutNP (fun h0 h1 => h1 h0.1)
    c4724 := cutNN (fun h0 h1 => h0.2.1 h1)
    c4732 := cutNP (fun h0 h1 => h1 h0.1)
    c4733 := cutNN (fun h0 h1 => h0.2.1 h1)
    c4741 := cutPPPPPP (fun h0 h1 h2 h3 h4 h5 => (row J.toIndex ho pref true 5 6 (by decide) (by decide) (by decide)).elim (fun h => h0 (tagOwn J.toIndex ho true 5 6 (by decide) h).symm) (fun ex => none1 (P := fun r => omitAt J.toIndex true 5 6 r) ex h1 h2 h3 h4 h5))
    c4742 := cutN (fun h0 => pureAbs J.toIndex false 0 6 (by decide) (J.reserved false) h0)
    c4744 := cutPPPP (fun h0 h1 h2 h3 => none2 (P := fun r => ph J.toIndex true 6 r) (pureHit J.toIndex ho true 6 (by decide)) h0 h1 h2 h3)
    c4745 := cutNP (fun h0 h1 => h1 h0.2)
    c4747 := cutNP (fun h0 h1 => h1 h0.2)
    c4749 := cutNP (fun h0 h1 => h1 h0.2)
    c4750 := cutNP (fun h0 h1 => h1 h0.1)
    c4751 := cutNP (fun h0 h1 => h1 h0.2)
    c4752 := cutNP (fun h0 h1 => h1 h0.1)
    c4761 := cutNNP (fun h0 h1 h2 => h2 (extraOwn J.toIndex true 0 0 3 (by decide) (by decide) h0 h1).symm)
    c4762 := cutNNP (fun h0 h1 h2 => h2 (extraOwn J.toIndex true 0 0 4 (by decide) (by decide) h0 h1).symm)
    c4763 := cutNNP (fun h0 h1 h2 => h2 (extraOwn J.toIndex true 0 0 5 (by decide) (by decide) h0 h1).symm)
    c4765 := cutNP (fun h0 h1 => h1 h0.1)
    c4774 := cutNP (fun h0 h1 => h1 h0.1)
    c4775 := cutNN (fun h0 h1 => h0.2.1 h1)
    c4783 := cutNP (fun h0 h1 => h1 h0.1)
    c4784 := cutNN (fun h0 h1 => h0.2.1 h1)
    c4785 := cutNNP (fun h0 h1 h2 => h2 (h0.2.2 0 (by decide) h1).symm)
    c4786 := cutNNP (fun h0 h1 h2 => h2 (h0.2.2 1 (by decide) h1).symm)
    c4788 := cutNNP (fun h0 h1 h2 => h2 (h0.2.2 3 (by decide) h1).symm)
    c4789 := cutNNP (fun h0 h1 h2 => h2 (h0.2.2 4 (by decide) h1).symm)
    c4791 := cutNNP (fun h0 h1 h2 => h2 (h0.2.2 6 (by decide) h1).symm)
    c4792 := cutNP (fun h0 h1 => h1 h0.1)
    c4793 := cutNN (fun h0 h1 => h0.2.1 h1)
    c4794 := cutNNP (fun h0 h1 h2 => h2 (h0.2.2 0 (by decide) h1).symm)
    c4795 := cutNNP (fun h0 h1 h2 => h2 (h0.2.2 1 (by decide) h1).symm)
    c4796 := cutNNP (fun h0 h1 h2 => h2 (h0.2.2 2 (by decide) h1).symm)
    c4797 := cutNNP (fun h0 h1 h2 => h2 (h0.2.2 3 (by decide) h1).symm)
    c4798 := cutNNP (fun h0 h1 h2 => h2 (h0.2.2 4 (by decide) h1).symm)
    c4800 := cutNNP (fun h0 h1 h2 => h2 (h0.2.2 6 (by decide) h1).symm)
    c4801 := cutNP (fun h0 h1 => h1 h0.1)
    c4802 := cutNN (fun h0 h1 => h0.2.1 h1)
    c4809 := cutNNP (fun h0 h1 h2 => h2 (h0.2.2 6 (by decide) h1).symm)
    c4810 := cutPPPPPP (fun h0 h1 h2 h3 h4 h5 => (row J.toIndex ho pref true 6 0 (by decide) (by decide) (by decide)).elim (fun h => h0 h) (fun ex => none1 (P := fun r => omitAt J.toIndex true 6 0 r) ex h1 h2 h3 h4 h5))
    c4815 := cutNNP (fun h0 h1 h2 => h2 (extraOwn J.toIndex true 0 1 4 (by decide) (by decide) h0 h1).symm)
    c4816 := cutNNP (fun h0 h1 h2 => h2 (extraOwn J.toIndex true 0 1 5 (by decide) (by decide) h0 h1).symm)
    c4818 := cutNP (fun h0 h1 => h1 h0.1)
    c4827 := cutNP (fun h0 h1 => h1 h0.1)
    c4828 := cutNN (fun h0 h1 => h0.2.1 h1)
    c4836 := cutNP (fun h0 h1 => h1 h0.1)
    c4839 := cutNNP (fun h0 h1 h2 => h2 (h0.2.2 1 (by decide) h1).symm)
    c4844 := cutNNP (fun h0 h1 h2 => h2 (h0.2.2 6 (by decide) h1).symm)
    c4845 := cutNP (fun h0 h1 => h1 h0.1)
    c4846 := cutNN (fun h0 h1 => h0.2.1 h1)
    c4848 := cutNNP (fun h0 h1 h2 => h2 (h0.2.2 1 (by decide) h1).symm)
    c4851 := cutNNP (fun h0 h1 h2 => h2 (h0.2.2 4 (by decide) h1).symm)
  }
theorem rules22 {K : Candidate} {f : V → OperandId 20} {c : Bool} (J : Ordered K f c (⟨6,1,1⟩ : Shape)) (ho : ∀ v, Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f) : Input22 (value J) := by
  classical
  exact {
    c4854 := cutNP (fun h0 h1 => h1 h0.1)
    c4855 := cutNN (fun h0 h1 => h0.2.1 h1)
    c4862 := cutNNP (fun h0 h1 h2 => h2 (h0.2.2 6 (by decide) h1).symm)
    c4863 := cutPPPPPP (fun h0 h1 h2 h3 h4 h5 => (row J.toIndex ho pref true 6 1 (by decide) (by decide) (by decide)).elim (fun h => h0 h) (fun ex => none1 (P := fun r => omitAt J.toIndex true 6 1 r) ex h1 h2 h3 h4 h5))
    c4867 := cutNNP (fun h0 h1 h2 => h2 (extraOwn J.toIndex true 0 2 3 (by decide) (by decide) h0 h1).symm)
    c4868 := cutNNP (fun h0 h1 h2 => h2 (extraOwn J.toIndex true 0 2 4 (by decide) (by decide) h0 h1).symm)
    c4869 := cutNNP (fun h0 h1 h2 => h2 (extraOwn J.toIndex true 0 2 5 (by decide) (by decide) h0 h1).symm)
    c4870 := cutNNP (fun h0 h1 h2 => h2 (extraOwn J.toIndex true 0 2 6 (by decide) (by decide) h0 h1).symm)
    c4871 := cutNP (fun h0 h1 => h1 h0.1)
    c4880 := cutNP (fun h0 h1 => h1 h0.1)
    c4881 := cutNN (fun h0 h1 => h0.2.1 h1)
    c4889 := cutNP (fun h0 h1 => h1 h0.1)
    c4890 := cutNN (fun h0 h1 => h0.2.1 h1)
    c4893 := cutNNP (fun h0 h1 h2 => h2 (h0.2.2 2 (by decide) h1).symm)
    c4894 := cutNNP (fun h0 h1 h2 => h2 (h0.2.2 3 (by decide) h1).symm)
    c4895 := cutNNP (fun h0 h1 h2 => h2 (h0.2.2 4 (by decide) h1).symm)
    c4898 := cutNP (fun h0 h1 => h1 h0.1)
    c4899 := cutNN (fun h0 h1 => h0.2.1 h1)
    c4902 := cutNNP (fun h0 h1 h2 => h2 (h0.2.2 2 (by decide) h1).symm)
    c4903 := cutNNP (fun h0 h1 h2 => h2 (h0.2.2 3 (by decide) h1).symm)
    c4904 := cutNNP (fun h0 h1 h2 => h2 (h0.2.2 4 (by decide) h1).symm)
    c4907 := cutNP (fun h0 h1 => h1 h0.1)
    c4908 := cutNN (fun h0 h1 => h0.2.1 h1)
    c4915 := cutNNP (fun h0 h1 h2 => h2 (h0.2.2 6 (by decide) h1).symm)
    c4916 := cutPPPPPP (fun h0 h1 h2 h3 h4 h5 => (row J.toIndex ho pref true 6 2 (by decide) (by decide) (by decide)).elim (fun h => h0 h) (fun ex => none1 (P := fun r => omitAt J.toIndex true 6 2 r) ex h1 h2 h3 h4 h5))
    c4920 := cutNNP (fun h0 h1 h2 => h2 (extraOwn J.toIndex true 0 3 3 (by decide) (by decide) h0 h1).symm)
    c4921 := cutNNP (fun h0 h1 h2 => h2 (extraOwn J.toIndex true 0 3 4 (by decide) (by decide) h0 h1).symm)
    c4922 := cutNNP (fun h0 h1 h2 => h2 (extraOwn J.toIndex true 0 3 5 (by decide) (by decide) h0 h1).symm)
    c4923 := cutNNP (fun h0 h1 h2 => h2 (extraOwn J.toIndex true 0 3 6 (by decide) (by decide) h0 h1).symm)
    c4924 := cutNP (fun h0 h1 => h1 h0.1)
    c4933 := cutNP (fun h0 h1 => h1 h0.1)
    c4934 := cutNN (fun h0 h1 => h0.2.1 h1)
    c4942 := cutNP (fun h0 h1 => h1 h0.1)
    c4943 := cutNN (fun h0 h1 => h0.2.1 h1)
    c4944 := cutNNP (fun h0 h1 h2 => h2 (h0.2.2 0 (by decide) h1).symm)
    c4945 := cutNNP (fun h0 h1 h2 => h2 (h0.2.2 1 (by decide) h1).symm)
    c4946 := cutNNP (fun h0 h1 h2 => h2 (h0.2.2 2 (by decide) h1).symm)
    c4947 := cutNNP (fun h0 h1 h2 => h2 (h0.2.2 3 (by decide) h1).symm)
    c4950 := cutNNP (fun h0 h1 h2 => h2 (h0.2.2 6 (by decide) h1).symm)
    c4951 := cutNP (fun h0 h1 => h1 h0.1)
    c4952 := cutNN (fun h0 h1 => h0.2.1 h1)
    c4955 := cutNNP (fun h0 h1 h2 => h2 (h0.2.2 2 (by decide) h1).symm)
    c4956 := cutNNP (fun h0 h1 h2 => h2 (h0.2.2 3 (by decide) h1).symm)
    c4957 := cutNNP (fun h0 h1 h2 => h2 (h0.2.2 4 (by decide) h1).symm)
    c4960 := cutNP (fun h0 h1 => h1 h0.1)
    c4961 := cutNN (fun h0 h1 => h0.2.1 h1)
    c4968 := cutNNP (fun h0 h1 h2 => h2 (h0.2.2 6 (by decide) h1).symm)
    c4969 := cutPPPPPP (fun h0 h1 h2 h3 h4 h5 => (row J.toIndex ho pref true 6 3 (by decide) (by decide) (by decide)).elim (fun h => h0 h) (fun ex => none1 (P := fun r => omitAt J.toIndex true 6 3 r) ex h1 h2 h3 h4 h5))
    c4974 := cutNNP (fun h0 h1 h2 => h2 (extraOwn J.toIndex true 0 4 4 (by decide) (by decide) h0 h1).symm)
    c4975 := cutNNP (fun h0 h1 h2 => h2 (extraOwn J.toIndex true 0 4 5 (by decide) (by decide) h0 h1).symm)
    c4976 := cutNNP (fun h0 h1 h2 => h2 (extraOwn J.toIndex true 0 4 6 (by decide) (by decide) h0 h1).symm)
    c4977 := cutNP (fun h0 h1 => h1 h0.1)
    c4986 := cutNP (fun h0 h1 => h1 h0.1)
    c4987 := cutNN (fun h0 h1 => h0.2.1 h1)
    c4995 := cutNP (fun h0 h1 => h1 h0.1)
    c4996 := cutNN (fun h0 h1 => h0.2.1 h1)
    c4997 := cutNNP (fun h0 h1 h2 => h2 (h0.2.2 0 (by decide) h1).symm)
    c4998 := cutNNP (fun h0 h1 h2 => h2 (h0.2.2 1 (by decide) h1).symm)
    c5001 := cutNNP (fun h0 h1 h2 => h2 (h0.2.2 4 (by decide) h1).symm)
    c5004 := cutNP (fun h0 h1 => h1 h0.1)
    c5005 := cutNN (fun h0 h1 => h0.2.1 h1)
    c5008 := cutNNP (fun h0 h1 h2 => h2 (h0.2.2 2 (by decide) h1).symm)
    c5010 := cutNNP (fun h0 h1 h2 => h2 (h0.2.2 4 (by decide) h1).symm)
    c5012 := cutNNP (fun h0 h1 h2 => h2 (h0.2.2 6 (by decide) h1).symm)
    c5013 := cutNP (fun h0 h1 => h1 h0.1)
    c5014 := cutNN (fun h0 h1 => h0.2.1 h1)
    c5021 := cutNNP (fun h0 h1 h2 => h2 (h0.2.2 6 (by decide) h1).symm)
    c5022 := cutPPPPPP (fun h0 h1 h2 h3 h4 h5 => (row J.toIndex ho pref true 6 4 (by decide) (by decide) (by decide)).elim (fun h => h0 h) (fun ex => none1 (P := fun r => omitAt J.toIndex true 6 4 r) ex h1 h2 h3 h4 h5))
    c5028 := cutNNP (fun h0 h1 h2 => h2 (extraOwn J.toIndex true 0 5 5 (by decide) (by decide) h0 h1).symm)
    c5030 := cutNP (fun h0 h1 => h1 h0.1)
    c5039 := cutNP (fun h0 h1 => h1 h0.1)
    c5040 := cutNN (fun h0 h1 => h0.2.1 h1)
    c5048 := cutNP (fun h0 h1 => h1 h0.1)
    c5049 := cutNN (fun h0 h1 => h0.2.1 h1)
    c5050 := cutNNP (fun h0 h1 h2 => h2 (h0.2.2 0 (by decide) h1).symm)
    c5051 := cutNNP (fun h0 h1 h2 => h2 (h0.2.2 1 (by decide) h1).symm)
    c5052 := cutNNP (fun h0 h1 h2 => h2 (h0.2.2 2 (by decide) h1).symm)
    c5055 := cutNNP (fun h0 h1 h2 => h2 (h0.2.2 5 (by decide) h1).symm)
    c5056 := cutNNP (fun h0 h1 h2 => h2 (h0.2.2 6 (by decide) h1).symm)
    c5057 := cutNP (fun h0 h1 => h1 h0.1)
  }
theorem rules23 {K : Candidate} {f : V → OperandId 20} {c : Bool} (J : Ordered K f c (⟨6,1,1⟩ : Shape)) (ho : ∀ v, Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f) : Input23 (value J) := by
  classical
  exact {
    c5058 := cutNN (fun h0 h1 => h0.2.1 h1)
    c5059 := cutNNP (fun h0 h1 h2 => h2 (h0.2.2 0 (by decide) h1).symm)
    c5061 := cutNNP (fun h0 h1 h2 => h2 (h0.2.2 2 (by decide) h1).symm)
    c5062 := cutNNP (fun h0 h1 h2 => h2 (h0.2.2 3 (by decide) h1).symm)
    c5063 := cutNNP (fun h0 h1 h2 => h2 (h0.2.2 4 (by decide) h1).symm)
    c5064 := cutNNP (fun h0 h1 h2 => h2 (h0.2.2 5 (by decide) h1).symm)
    c5065 := cutNNP (fun h0 h1 h2 => h2 (h0.2.2 6 (by decide) h1).symm)
    c5066 := cutNP (fun h0 h1 => h1 h0.1)
    c5067 := cutNN (fun h0 h1 => h0.2.1 h1)
    c5074 := cutNNP (fun h0 h1 h2 => h2 (h0.2.2 6 (by decide) h1).symm)
    c5075 := cutPPPPPP (fun h0 h1 h2 h3 h4 h5 => (row J.toIndex ho pref true 6 5 (by decide) (by decide) (by decide)).elim (fun h => h0 h) (fun ex => none1 (P := fun r => omitAt J.toIndex true 6 5 r) ex h1 h2 h3 h4 h5))
    c5090 := cutNN (fun h0 h1 => pureAbs J.toIndex true 2 0 (by decide) h0 h1)
    c5091 := cutNN (fun h0 h1 => pureAbs J.toIndex true 2 1 (by decide) h0 h1)
    c5092 := cutNN (fun h0 h1 => pureAbs J.toIndex true 2 2 (by decide) h0 h1)
    c5093 := cutNN (fun h0 h1 => pureAbs J.toIndex true 2 3 (by decide) h0 h1)
    c5094 := cutNN (fun h0 h1 => pureAbs J.toIndex true 2 4 (by decide) h0 h1)
    c5095 := cutNN (fun h0 h1 => pureAbs J.toIndex true 2 5 (by decide) h0 h1)
    c5096 := cutNN (fun h0 h1 => pureAbs J.toIndex true 2 6 (by decide) h0 h1)
    c5097 := cutNN (fun h0 h1 => pureAbs J.toIndex true 3 0 (by decide) h0 h1)
    c5098 := cutNN (fun h0 h1 => pureAbs J.toIndex true 3 1 (by decide) h0 h1)
    c5099 := cutNN (fun h0 h1 => pureAbs J.toIndex true 3 2 (by decide) h0 h1)
    c5100 := cutNN (fun h0 h1 => pureAbs J.toIndex true 3 3 (by decide) h0 h1)
    c5101 := cutNN (fun h0 h1 => pureAbs J.toIndex true 3 4 (by decide) h0 h1)
    c5102 := cutNN (fun h0 h1 => pureAbs J.toIndex true 3 5 (by decide) h0 h1)
    c5103 := cutNN (fun h0 h1 => pureAbs J.toIndex true 3 6 (by decide) h0 h1)
    c5106 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 0 1 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 0 = 2 from h2, show J.r true 1 = 1 from h3] at l
        exact (by decide : ¬ 2 ≤ 1) l))
    c5108 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 0 1 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 0 = 3 from h2, show J.r true 1 = 1 from h3] at l
        exact (by decide : ¬ 3 ≤ 1) l))
    c5111 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 0 1 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 0 = 4 from h2, show J.r true 1 = 1 from h3] at l
        exact (by decide : ¬ 4 ≤ 1) l))
    c5113 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 0 1 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 0 = 4 from h2, show J.r true 1 = 3 from h3] at l
        exact (by decide : ¬ 4 ≤ 3) l))
    c5125 := cutNN (fun h0 h1 => (by
        have l := (J.sorted 0 1 (by decide) (by decide) (by decide)).1
        rw [show J.r false 0 = 2 from h0,show J.r false 1 = 0 from h1] at l
        exact (by decide : ¬ 2 ≤ 0) l))
    c5131 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 0 1 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 0 = 3 from h2, show J.r true 1 = 1 from h3] at l
        exact (by decide : ¬ 3 ≤ 1) l))
    c5136 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 0 1 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 0 = 4 from h2, show J.r true 1 = 3 from h3] at l
        exact (by decide : ¬ 4 ≤ 3) l))
    c5137 := cutNN (fun h0 h1 => (by
        have l := (J.sorted 0 1 (by decide) (by decide) (by decide)).1
        rw [show J.r false 0 = 3 from h0,show J.r false 1 = 0 from h1] at l
        exact (by decide : ¬ 3 ≤ 0) l))
    c5139 := cutNN (fun h0 h1 => (by
        have l := (J.sorted 0 1 (by decide) (by decide) (by decide)).1
        rw [show J.r false 0 = 3 from h0,show J.r false 1 = 2 from h1] at l
        exact (by decide : ¬ 3 ≤ 2) l))
    c5142 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 0 1 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 0 = 2 from h2, show J.r true 1 = 1 from h3] at l
        exact (by decide : ¬ 2 ≤ 1) l))
    c5150 := cutNN (fun h0 h1 => (by
        have l := (J.sorted 0 1 (by decide) (by decide) (by decide)).1
        rw [show J.r false 0 = 5 from h0,show J.r false 1 = 0 from h1] at l
        exact (by decide : ¬ 5 ≤ 0) l))
    c5152 := cutNN (fun h0 h1 => (by
        have l := (J.sorted 0 1 (by decide) (by decide) (by decide)).1
        rw [show J.r false 0 = 5 from h0,show J.r false 1 = 2 from h1] at l
        exact (by decide : ¬ 5 ≤ 2) l))
    c5153 := cutNN (fun h0 h1 => (by
        have l := (J.sorted 0 1 (by decide) (by decide) (by decide)).1
        rw [show J.r false 0 = 5 from h0,show J.r false 1 = 3 from h1] at l
        exact (by decide : ¬ 5 ≤ 3) l))
    c5166 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 1 2 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 1 = 2 from h2, show J.r true 2 = 1 from h3] at l
        exact (by decide : ¬ 2 ≤ 1) l))
    c5168 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 1 2 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 1 = 3 from h2, show J.r true 2 = 1 from h3] at l
        exact (by decide : ¬ 3 ≤ 1) l))
    c5171 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 1 2 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 1 = 4 from h2, show J.r true 2 = 1 from h3] at l
        exact (by decide : ¬ 4 ≤ 1) l))
    c5185 := cutNN (fun h0 h1 => (by
        have l := (J.sorted 1 2 (by decide) (by decide) (by decide)).1
        rw [show J.r false 1 = 2 from h0,show J.r false 2 = 0 from h1] at l
        exact (by decide : ¬ 2 ≤ 0) l))
    c5191 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 1 2 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 1 = 3 from h2, show J.r true 2 = 1 from h3] at l
        exact (by decide : ¬ 3 ≤ 1) l))
    c5194 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 1 2 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 1 = 4 from h2, show J.r true 2 = 1 from h3] at l
        exact (by decide : ¬ 4 ≤ 1) l))
    c5196 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 1 2 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 1 = 4 from h2, show J.r true 2 = 3 from h3] at l
        exact (by decide : ¬ 4 ≤ 3) l))
    c5197 := cutNN (fun h0 h1 => (by
        have l := (J.sorted 1 2 (by decide) (by decide) (by decide)).1
        rw [show J.r false 1 = 3 from h0,show J.r false 2 = 0 from h1] at l
        exact (by decide : ¬ 3 ≤ 0) l))
    c5199 := cutNN (fun h0 h1 => (by
        have l := (J.sorted 1 2 (by decide) (by decide) (by decide)).1
        rw [show J.r false 1 = 3 from h0,show J.r false 2 = 2 from h1] at l
        exact (by decide : ¬ 3 ≤ 2) l))
    c5202 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 1 2 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 1 = 2 from h2, show J.r true 2 = 1 from h3] at l
        exact (by decide : ¬ 2 ≤ 1) l))
    c5207 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 1 2 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 1 = 4 from h2, show J.r true 2 = 1 from h3] at l
        exact (by decide : ¬ 4 ≤ 1) l))
    c5210 := cutNN (fun h0 h1 => (by
        have l := (J.sorted 1 2 (by decide) (by decide) (by decide)).1
        rw [show J.r false 1 = 5 from h0,show J.r false 2 = 0 from h1] at l
        exact (by decide : ¬ 5 ≤ 0) l))
    c5212 := cutNN (fun h0 h1 => (by
        have l := (J.sorted 1 2 (by decide) (by decide) (by decide)).1
        rw [show J.r false 1 = 5 from h0,show J.r false 2 = 2 from h1] at l
        exact (by decide : ¬ 5 ≤ 2) l))
    c5213 := cutNN (fun h0 h1 => (by
        have l := (J.sorted 1 2 (by decide) (by decide) (by decide)).1
        rw [show J.r false 1 = 5 from h0,show J.r false 2 = 3 from h1] at l
        exact (by decide : ¬ 5 ≤ 3) l))
    c5245 := cutNN (fun h0 h1 => (by
        have l := (J.sorted 2 3 (by decide) (by decide) (by decide)).1
        rw [show J.r false 2 = 2 from h0,show J.r false 3 = 0 from h1] at l
        exact (by decide : ¬ 2 ≤ 0) l))
    c5251 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 2 3 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 2 = 3 from h2, show J.r true 3 = 1 from h3] at l
        exact (by decide : ¬ 3 ≤ 1) l))
    c5254 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 2 3 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 2 = 4 from h2, show J.r true 3 = 1 from h3] at l
        exact (by decide : ¬ 4 ≤ 1) l))
    c5256 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 2 3 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 2 = 4 from h2, show J.r true 3 = 3 from h3] at l
        exact (by decide : ¬ 4 ≤ 3) l))
    c5257 := cutNN (fun h0 h1 => (by
        have l := (J.sorted 2 3 (by decide) (by decide) (by decide)).1
        rw [show J.r false 2 = 3 from h0,show J.r false 3 = 0 from h1] at l
        exact (by decide : ¬ 3 ≤ 0) l))
    c5259 := cutNN (fun h0 h1 => (by
        have l := (J.sorted 2 3 (by decide) (by decide) (by decide)).1
        rw [show J.r false 2 = 3 from h0,show J.r false 3 = 2 from h1] at l
        exact (by decide : ¬ 3 ≤ 2) l))
    c5262 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 2 3 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 2 = 2 from h2, show J.r true 3 = 1 from h3] at l
        exact (by decide : ¬ 2 ≤ 1) l))
    c5267 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 2 3 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 2 = 4 from h2, show J.r true 3 = 1 from h3] at l
        exact (by decide : ¬ 4 ≤ 1) l))
    c5268 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 2 3 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 2 = 4 from h2, show J.r true 3 = 2 from h3] at l
        exact (by decide : ¬ 4 ≤ 2) l))
    c5270 := cutNN (fun h0 h1 => (by
        have l := (J.sorted 2 3 (by decide) (by decide) (by decide)).1
        rw [show J.r false 2 = 5 from h0,show J.r false 3 = 0 from h1] at l
        exact (by decide : ¬ 5 ≤ 0) l))
    c5272 := cutNN (fun h0 h1 => (by
        have l := (J.sorted 2 3 (by decide) (by decide) (by decide)).1
        rw [show J.r false 2 = 5 from h0,show J.r false 3 = 2 from h1] at l
        exact (by decide : ¬ 5 ≤ 2) l))
    c5273 := cutNN (fun h0 h1 => (by
        have l := (J.sorted 2 3 (by decide) (by decide) (by decide)).1
        rw [show J.r false 2 = 5 from h0,show J.r false 3 = 3 from h1] at l
        exact (by decide : ¬ 5 ≤ 3) l))
    c5305 := cutNN (fun h0 h1 => (by
        have l := (J.sorted 3 4 (by decide) (by decide) (by decide)).1
        rw [show J.r false 3 = 2 from h0,show J.r false 4 = 0 from h1] at l
        exact (by decide : ¬ 2 ≤ 0) l))
    c5314 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 3 4 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 3 = 4 from h2, show J.r true 4 = 1 from h3] at l
        exact (by decide : ¬ 4 ≤ 1) l))
    c5317 := cutNN (fun h0 h1 => (by
        have l := (J.sorted 3 4 (by decide) (by decide) (by decide)).1
        rw [show J.r false 3 = 3 from h0,show J.r false 4 = 0 from h1] at l
        exact (by decide : ¬ 3 ≤ 0) l))
    c5319 := cutNN (fun h0 h1 => (by
        have l := (J.sorted 3 4 (by decide) (by decide) (by decide)).1
        rw [show J.r false 3 = 3 from h0,show J.r false 4 = 2 from h1] at l
        exact (by decide : ¬ 3 ≤ 2) l))
    c5328 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 3 4 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 3 = 4 from h2, show J.r true 4 = 2 from h3] at l
        exact (by decide : ¬ 4 ≤ 2) l))
    c5330 := cutNN (fun h0 h1 => (by
        have l := (J.sorted 3 4 (by decide) (by decide) (by decide)).1
        rw [show J.r false 3 = 5 from h0,show J.r false 4 = 0 from h1] at l
        exact (by decide : ¬ 5 ≤ 0) l))
    c5332 := cutNN (fun h0 h1 => (by
        have l := (J.sorted 3 4 (by decide) (by decide) (by decide)).1
        rw [show J.r false 3 = 5 from h0,show J.r false 4 = 2 from h1] at l
        exact (by decide : ¬ 5 ≤ 2) l))
    c5333 := cutNN (fun h0 h1 => (by
        have l := (J.sorted 3 4 (by decide) (by decide) (by decide)).1
        rw [show J.r false 3 = 5 from h0,show J.r false 4 = 3 from h1] at l
        exact (by decide : ¬ 5 ≤ 3) l))
    c5336 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 3 4 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 3 = 2 from h2, show J.r true 4 = 1 from h3] at l
        exact (by decide : ¬ 2 ≤ 1) l))
    c5338 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 3 4 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 3 = 3 from h2, show J.r true 4 = 1 from h3] at l
        exact (by decide : ¬ 3 ≤ 1) l))
    c5341 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 3 4 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 3 = 4 from h2, show J.r true 4 = 1 from h3] at l
        exact (by decide : ¬ 4 ≤ 1) l))
    c5342 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 3 4 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 3 = 4 from h2, show J.r true 4 = 2 from h3] at l
        exact (by decide : ¬ 4 ≤ 2) l))
    c5365 := cutNN (fun h0 h1 => (by
        have l := (J.sorted 4 5 (by decide) (by decide) (by decide)).1
        rw [show J.r false 4 = 2 from h0,show J.r false 5 = 0 from h1] at l
        exact (by decide : ¬ 2 ≤ 0) l))
    c5377 := cutNN (fun h0 h1 => (by
        have l := (J.sorted 4 5 (by decide) (by decide) (by decide)).1
        rw [show J.r false 4 = 3 from h0,show J.r false 5 = 0 from h1] at l
        exact (by decide : ¬ 3 ≤ 0) l))
    c5379 := cutNN (fun h0 h1 => (by
        have l := (J.sorted 4 5 (by decide) (by decide) (by decide)).1
        rw [show J.r false 4 = 3 from h0,show J.r false 5 = 2 from h1] at l
        exact (by decide : ¬ 3 ≤ 2) l))
    c5382 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 4 5 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 4 = 2 from h2, show J.r true 5 = 1 from h3] at l
        exact (by decide : ¬ 2 ≤ 1) l))
  }

end Cached8101.CP611Trace
