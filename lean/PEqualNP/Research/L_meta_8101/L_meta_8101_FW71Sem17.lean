import PEqualNP.Research.L_meta_8101.L_meta_8101_FW71Value
namespace Cached8101.FW71Trace
open FullSix
variable {single : Bool}
set_option maxRecDepth 12000
set_option linter.unusedVariables false
theorem rules34 (D : Diagram 0 true) : Input34 (value D) := by
  classical
  exact {
    c4545 := cutNN (fun h0 h1 => FullSix.capacityCut {2,6} (D.ownCap (by decide) 7 (by decide)) (by decide) (by simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]; exact ⟨h0,h1⟩))
    c4547 := cutNN (fun h0 h1 => FullSix.capacityCut {3,4} (D.ownCap (by decide) 7 (by decide)) (by decide) (by simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]; exact ⟨h0,h1⟩))
    c4548 := cutNN (fun h0 h1 => FullSix.capacityCut {3,5} (D.ownCap (by decide) 7 (by decide)) (by decide) (by simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]; exact ⟨h0,h1⟩))
    c4549 := cutNN (fun h0 h1 => FullSix.capacityCut {3,6} (D.ownCap (by decide) 7 (by decide)) (by decide) (by simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]; exact ⟨h0,h1⟩))
    c4551 := cutNN (fun h0 h1 => FullSix.capacityCut {4,5} (D.ownCap (by decide) 7 (by decide)) (by decide) (by simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]; exact ⟨h0,h1⟩))
    c4552 := cutNN (fun h0 h1 => FullSix.capacityCut {4,6} (D.ownCap (by decide) 7 (by decide)) (by decide) (by simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]; exact ⟨h0,h1⟩))
    c4554 := cutNN (fun h0 h1 => FullSix.capacityCut {5,6} (D.ownCap (by decide) 7 (by decide)) (by decide) (by simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]; exact ⟨h0,h1⟩))
    c4557 := cutNP (fun h0 h1 => h1 h0.1)
    c4558 := cutNN (fun h0 h1 => h0.2.1 h1)
    c4559 := cutNP (fun h0 h1 => h1 h0.2.2)
    c4560 := cutNP (fun h0 h1 => h1 h0.1)
    c4561 := cutNN (fun h0 h1 => h0.2.1 h1)
    c4562 := cutNP (fun h0 h1 => h1 h0.2.2)
    c4563 := cutNP (fun h0 h1 => h1 h0.1)
    c4564 := cutNN (fun h0 h1 => h0.2.1 h1)
    c4565 := cutNP (fun h0 h1 => h1 h0.2.2)
    c4566 := cutNP (fun h0 h1 => h1 h0.1)
    c4567 := cutNN (fun h0 h1 => h0.2.1 h1)
    c4568 := cutNP (fun h0 h1 => h1 h0.2.2)
    c4569 := cutNP (fun h0 h1 => h1 h0.1)
    c4570 := cutNN (fun h0 h1 => h0.2.1 h1)
    c4571 := cutNP (fun h0 h1 => h1 h0.2.2)
    c4572 := cutNP (fun h0 h1 => h1 h0.1)
    c4574 := cutNP (fun h0 h1 => h1 h0.2.2)
    c4575 := FullSix.row D 7 0 (by decide)
    c4576 := cutNP (fun h0 h1 => h1 h0.1)
    c4577 := cutNN (fun h0 h1 => h0.2.1 h1)
    c4578 := cutNP (fun h0 h1 => h1 h0.2.2)
    c4579 := cutNP (fun h0 h1 => h1 h0.1)
    c4580 := cutNN (fun h0 h1 => h0.2.1 h1)
    c4581 := cutNP (fun h0 h1 => h1 h0.2.2)
    c4582 := cutNP (fun h0 h1 => h1 h0.1)
    c4583 := cutNN (fun h0 h1 => h0.2.1 h1)
    c4584 := cutNP (fun h0 h1 => h1 h0.2.2)
    c4585 := cutNP (fun h0 h1 => h1 h0.1)
    c4586 := cutNN (fun h0 h1 => h0.2.1 h1)
    c4587 := cutNP (fun h0 h1 => h1 h0.2.2)
    c4588 := cutNP (fun h0 h1 => h1 h0.1)
    c4589 := cutNN (fun h0 h1 => h0.2.1 h1)
    c4590 := cutNP (fun h0 h1 => h1 h0.2.2)
    c4591 := cutNP (fun h0 h1 => h1 h0.1)
    c4592 := cutNN (fun h0 h1 => h0.2.1 h1)
    c4593 := cutNP (fun h0 h1 => h1 h0.2.2)
    c4594 := FullSix.row D 7 1 (by decide)
    c4595 := cutNP (fun h0 h1 => h1 h0.1)
    c4596 := cutNN (fun h0 h1 => h0.2.1 h1)
    c4597 := cutNP (fun h0 h1 => h1 h0.2.2)
    c4598 := cutNP (fun h0 h1 => h1 h0.1)
    c4599 := cutNN (fun h0 h1 => h0.2.1 h1)
    c4600 := cutNP (fun h0 h1 => h1 h0.2.2)
    c4601 := cutNP (fun h0 h1 => h1 h0.1)
    c4602 := cutNN (fun h0 h1 => h0.2.1 h1)
    c4603 := cutNP (fun h0 h1 => h1 h0.2.2)
    c4604 := cutNP (fun h0 h1 => h1 h0.1)
    c4605 := cutNN (fun h0 h1 => h0.2.1 h1)
    c4606 := cutNP (fun h0 h1 => h1 h0.2.2)
    c4607 := cutNP (fun h0 h1 => h1 h0.1)
    c4608 := cutNN (fun h0 h1 => h0.2.1 h1)
    c4609 := cutNP (fun h0 h1 => h1 h0.2.2)
    c4610 := cutNP (fun h0 h1 => h1 h0.1)
    c4611 := cutNN (fun h0 h1 => h0.2.1 h1)
    c4612 := cutNP (fun h0 h1 => h1 h0.2.2)
    c4613 := FullSix.row D 7 2 (by decide)
    c4614 := cutNP (fun h0 h1 => h1 h0.1)
    c4615 := cutNN (fun h0 h1 => h0.2.1 h1)
    c4616 := cutNP (fun h0 h1 => h1 h0.2.2)
    c4617 := cutNP (fun h0 h1 => h1 h0.1)
    c4618 := cutNN (fun h0 h1 => h0.2.1 h1)
    c4619 := cutNP (fun h0 h1 => h1 h0.2.2)
    c4620 := cutNP (fun h0 h1 => h1 h0.1)
    c4621 := cutNN (fun h0 h1 => h0.2.1 h1)
    c4622 := cutNP (fun h0 h1 => h1 h0.2.2)
    c4623 := cutNP (fun h0 h1 => h1 h0.1)
    c4624 := cutNN (fun h0 h1 => h0.2.1 h1)
    c4625 := cutNP (fun h0 h1 => h1 h0.2.2)
    c4626 := cutNP (fun h0 h1 => h1 h0.1)
    c4627 := cutNN (fun h0 h1 => h0.2.1 h1)
    c4628 := cutNP (fun h0 h1 => h1 h0.2.2)
    c4629 := cutNP (fun h0 h1 => h1 h0.1)
    c4630 := cutNN (fun h0 h1 => h0.2.1 h1)
  }
theorem rules35 (D : Diagram 0 true) : Input35 (value D) := by
  classical
  exact {
    c4631 := cutNP (fun h0 h1 => h1 h0.2.2)
    c4632 := FullSix.row D 7 3 (by decide)
    c4633 := cutNP (fun h0 h1 => h1 h0.1)
    c4635 := cutNP (fun h0 h1 => h1 h0.2.2)
    c4636 := cutNP (fun h0 h1 => h1 h0.1)
    c4637 := cutNN (fun h0 h1 => h0.2.1 h1)
    c4638 := cutNP (fun h0 h1 => h1 h0.2.2)
    c4639 := cutNP (fun h0 h1 => h1 h0.1)
    c4640 := cutNN (fun h0 h1 => h0.2.1 h1)
    c4641 := cutNP (fun h0 h1 => h1 h0.2.2)
    c4642 := cutNP (fun h0 h1 => h1 h0.1)
    c4643 := cutNN (fun h0 h1 => h0.2.1 h1)
    c4644 := cutNP (fun h0 h1 => h1 h0.2.2)
    c4645 := cutNP (fun h0 h1 => h1 h0.1)
    c4646 := cutNN (fun h0 h1 => h0.2.1 h1)
    c4647 := cutNP (fun h0 h1 => h1 h0.2.2)
    c4648 := cutNP (fun h0 h1 => h1 h0.1)
    c4649 := cutNN (fun h0 h1 => h0.2.1 h1)
    c4650 := cutNP (fun h0 h1 => h1 h0.2.2)
    c4651 := FullSix.row D 7 4 (by decide)
    c4652 := cutNP (fun h0 h1 => h1 h0.1)
    c4654 := cutNP (fun h0 h1 => h1 h0.2.2)
    c4655 := cutNP (fun h0 h1 => h1 h0.1)
    c4656 := cutNN (fun h0 h1 => h0.2.1 h1)
    c4657 := cutNP (fun h0 h1 => h1 h0.2.2)
    c4658 := cutNP (fun h0 h1 => h1 h0.1)
    c4659 := cutNN (fun h0 h1 => h0.2.1 h1)
    c4660 := cutNP (fun h0 h1 => h1 h0.2.2)
    c4661 := cutNP (fun h0 h1 => h1 h0.1)
    c4662 := cutNN (fun h0 h1 => h0.2.1 h1)
    c4663 := cutNP (fun h0 h1 => h1 h0.2.2)
    c4664 := cutNP (fun h0 h1 => h1 h0.1)
    c4665 := cutNN (fun h0 h1 => h0.2.1 h1)
    c4666 := cutNP (fun h0 h1 => h1 h0.2.2)
    c4667 := cutNP (fun h0 h1 => h1 h0.1)
    c4668 := cutNN (fun h0 h1 => h0.2.1 h1)
    c4669 := cutNP (fun h0 h1 => h1 h0.2.2)
    c4670 := FullSix.row D 7 5 (by decide)
    c4672 := cutNN (fun h0 h1 => h0.2.1 h1)
    c4674 := cutNP (fun h0 h1 => h1 h0.1)
    c4675 := cutNN (fun h0 h1 => h0.2.1 h1)
    c4676 := cutNP (fun h0 h1 => h1 h0.2.2)
    c4677 := cutNP (fun h0 h1 => h1 h0.1)
    c4679 := cutNP (fun h0 h1 => h1 h0.2.2)
    c4680 := cutNP (fun h0 h1 => h1 h0.1)
    c4682 := cutNP (fun h0 h1 => h1 h0.2.2)
    c4683 := cutNP (fun h0 h1 => h1 h0.1)
    c4684 := cutNN (fun h0 h1 => h0.2.1 h1)
    c4685 := cutNP (fun h0 h1 => h1 h0.2.2)
    c4686 := cutNP (fun h0 h1 => h1 h0.1)
    c4688 := cutNP (fun h0 h1 => h1 h0.2.2)
    c4689 := FullSix.row D 7 6 (by decide)
    c4690 := FullSix.demandRow D rfl 7
    c4691 := cutNP (fun h0 h1 => h1 (D.lex 0 (by decide) 0 (by
      intro j hj
      fin_cases j
      · exact False.elim ((by decide : ¬ (0 : Fin 5)<0) hj)
      · exact False.elim ((by decide : ¬ (1 : Fin 5)<0) hj)
      · exact False.elim ((by decide : ¬ (2 : Fin 5)<0) hj)
      · exact False.elim ((by decide : ¬ (3 : Fin 5)<0) hj)
      · exact False.elim ((by decide : ¬ (4 : Fin 5)<0) hj)) h0))
    c4692 := cutPPNP (fun h0 h1 h2 h3 => h3 (D.lex 0 (by decide) 1 (by
      intro j hj
      fin_cases j
      · exact ⟨fun h => (h0 h).elim,fun h => (h1 h).elim⟩
      · exact False.elim ((by decide : ¬ (1 : Fin 5)<1) hj)
      · exact False.elim ((by decide : ¬ (2 : Fin 5)<1) hj)
      · exact False.elim ((by decide : ¬ (3 : Fin 5)<1) hj)
      · exact False.elim ((by decide : ¬ (4 : Fin 5)<1) hj)) h2))
    c4693 := cutNNNP (fun h0 h1 h2 h3 => h3 (D.lex 0 (by decide) 1 (by
      intro j hj
      fin_cases j
      · exact ⟨fun _ => h1,fun _ => h0⟩
      · exact False.elim ((by decide : ¬ (1 : Fin 5)<1) hj)
      · exact False.elim ((by decide : ¬ (2 : Fin 5)<1) hj)
      · exact False.elim ((by decide : ¬ (3 : Fin 5)<1) hj)
      · exact False.elim ((by decide : ¬ (4 : Fin 5)<1) hj)) h2))
    c4694 := cutPPPPNP (fun h0 h1 h2 h3 h4 h5 => h5 (D.lex 0 (by decide) 2 (by
      intro j hj
      fin_cases j
      · exact ⟨fun h => (h0 h).elim,fun h => (h1 h).elim⟩
      · exact ⟨fun h => (h2 h).elim,fun h => (h3 h).elim⟩
      · exact False.elim ((by decide : ¬ (2 : Fin 5)<2) hj)
      · exact False.elim ((by decide : ¬ (3 : Fin 5)<2) hj)
      · exact False.elim ((by decide : ¬ (4 : Fin 5)<2) hj)) h4))
    c4695 := cutPPNNNP (fun h0 h1 h2 h3 h4 h5 => h5 (D.lex 0 (by decide) 2 (by
      intro j hj
      fin_cases j
      · exact ⟨fun h => (h0 h).elim,fun h => (h1 h).elim⟩
      · exact ⟨fun _ => h3,fun _ => h2⟩
      · exact False.elim ((by decide : ¬ (2 : Fin 5)<2) hj)
      · exact False.elim ((by decide : ¬ (3 : Fin 5)<2) hj)
      · exact False.elim ((by decide : ¬ (4 : Fin 5)<2) hj)) h4))
    c4696 := cutNNPPNP (fun h0 h1 h2 h3 h4 h5 => h5 (D.lex 0 (by decide) 2 (by
      intro j hj
      fin_cases j
      · exact ⟨fun _ => h1,fun _ => h0⟩
      · exact ⟨fun h => (h2 h).elim,fun h => (h3 h).elim⟩
      · exact False.elim ((by decide : ¬ (2 : Fin 5)<2) hj)
      · exact False.elim ((by decide : ¬ (3 : Fin 5)<2) hj)
      · exact False.elim ((by decide : ¬ (4 : Fin 5)<2) hj)) h4))
    c4697 := cutNNNNNP (fun h0 h1 h2 h3 h4 h5 => h5 (D.lex 0 (by decide) 2 (by
      intro j hj
      fin_cases j
      · exact ⟨fun _ => h1,fun _ => h0⟩
      · exact ⟨fun _ => h3,fun _ => h2⟩
      · exact False.elim ((by decide : ¬ (2 : Fin 5)<2) hj)
      · exact False.elim ((by decide : ¬ (3 : Fin 5)<2) hj)
      · exact False.elim ((by decide : ¬ (4 : Fin 5)<2) hj)) h4))
    c4700 := cutPPNNPPNP (fun h0 h1 h2 h3 h4 h5 h6 h7 => h7 (D.lex 0 (by decide) 3 (by
      intro j hj
      fin_cases j
      · exact ⟨fun h => (h0 h).elim,fun h => (h1 h).elim⟩
      · exact ⟨fun _ => h3,fun _ => h2⟩
      · exact ⟨fun h => (h4 h).elim,fun h => (h5 h).elim⟩
      · exact False.elim ((by decide : ¬ (3 : Fin 5)<3) hj)
      · exact False.elim ((by decide : ¬ (4 : Fin 5)<3) hj)) h6))
    c4702 := cutNNPPPPNP (fun h0 h1 h2 h3 h4 h5 h6 h7 => h7 (D.lex 0 (by decide) 3 (by
      intro j hj
      fin_cases j
      · exact ⟨fun _ => h1,fun _ => h0⟩
      · exact ⟨fun h => (h2 h).elim,fun h => (h3 h).elim⟩
      · exact ⟨fun h => (h4 h).elim,fun h => (h5 h).elim⟩
      · exact False.elim ((by decide : ¬ (3 : Fin 5)<3) hj)
      · exact False.elim ((by decide : ¬ (4 : Fin 5)<3) hj)) h6))
    c4704 := cutNNNNPPNP (fun h0 h1 h2 h3 h4 h5 h6 h7 => h7 (D.lex 0 (by decide) 3 (by
      intro j hj
      fin_cases j
      · exact ⟨fun _ => h1,fun _ => h0⟩
      · exact ⟨fun _ => h3,fun _ => h2⟩
      · exact ⟨fun h => (h4 h).elim,fun h => (h5 h).elim⟩
      · exact False.elim ((by decide : ¬ (3 : Fin 5)<3) hj)
      · exact False.elim ((by decide : ¬ (4 : Fin 5)<3) hj)) h6))
    c4707 := cutPPPPPPNNNP (fun h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 => h9 (D.lex 0 (by decide) 4 (by
      intro j hj
      fin_cases j
      · exact ⟨fun h => (h0 h).elim,fun h => (h1 h).elim⟩
      · exact ⟨fun h => (h2 h).elim,fun h => (h3 h).elim⟩
      · exact ⟨fun h => (h4 h).elim,fun h => (h5 h).elim⟩
      · exact ⟨fun _ => h7,fun _ => h6⟩
      · exact False.elim ((by decide : ¬ (4 : Fin 5)<4) hj)) h8))
    c4710 := cutPPNNPPPPNP (fun h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 => h9 (D.lex 0 (by decide) 4 (by
      intro j hj
      fin_cases j
      · exact ⟨fun h => (h0 h).elim,fun h => (h1 h).elim⟩
      · exact ⟨fun _ => h3,fun _ => h2⟩
      · exact ⟨fun h => (h4 h).elim,fun h => (h5 h).elim⟩
      · exact ⟨fun h => (h6 h).elim,fun h => (h7 h).elim⟩
      · exact False.elim ((by decide : ¬ (4 : Fin 5)<4) hj)) h8))
    c4714 := cutNNPPPPPPNP (fun h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 => h9 (D.lex 0 (by decide) 4 (by
      intro j hj
      fin_cases j
      · exact ⟨fun _ => h1,fun _ => h0⟩
      · exact ⟨fun h => (h2 h).elim,fun h => (h3 h).elim⟩
      · exact ⟨fun h => (h4 h).elim,fun h => (h5 h).elim⟩
      · exact ⟨fun h => (h6 h).elim,fun h => (h7 h).elim⟩
      · exact False.elim ((by decide : ¬ (4 : Fin 5)<4) hj)) h8))
    c4718 := cutNNNNPPPPNP (fun h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 => h9 (D.lex 0 (by decide) 4 (by
      intro j hj
      fin_cases j
      · exact ⟨fun _ => h1,fun _ => h0⟩
      · exact ⟨fun _ => h3,fun _ => h2⟩
      · exact ⟨fun h => (h4 h).elim,fun h => (h5 h).elim⟩
      · exact ⟨fun h => (h6 h).elim,fun h => (h7 h).elim⟩
      · exact False.elim ((by decide : ¬ (4 : Fin 5)<4) hj)) h8))
    c4722 := cutNP (fun h0 h1 => h1 (D.lex 1 (by decide) 0 (by
      intro j hj
      fin_cases j
      · exact False.elim ((by decide : ¬ (0 : Fin 5)<0) hj)
      · exact False.elim ((by decide : ¬ (1 : Fin 5)<0) hj)
      · exact False.elim ((by decide : ¬ (2 : Fin 5)<0) hj)
      · exact False.elim ((by decide : ¬ (3 : Fin 5)<0) hj)
      · exact False.elim ((by decide : ¬ (4 : Fin 5)<0) hj)) h0))
    c4723 := cutPPNP (fun h0 h1 h2 h3 => h3 (D.lex 1 (by decide) 1 (by
      intro j hj
      fin_cases j
      · exact ⟨fun h => (h0 h).elim,fun h => (h1 h).elim⟩
      · exact False.elim ((by decide : ¬ (1 : Fin 5)<1) hj)
      · exact False.elim ((by decide : ¬ (2 : Fin 5)<1) hj)
      · exact False.elim ((by decide : ¬ (3 : Fin 5)<1) hj)
      · exact False.elim ((by decide : ¬ (4 : Fin 5)<1) hj)) h2))
    c4724 := cutNNNP (fun h0 h1 h2 h3 => h3 (D.lex 1 (by decide) 1 (by
      intro j hj
      fin_cases j
      · exact ⟨fun _ => h1,fun _ => h0⟩
      · exact False.elim ((by decide : ¬ (1 : Fin 5)<1) hj)
      · exact False.elim ((by decide : ¬ (2 : Fin 5)<1) hj)
      · exact False.elim ((by decide : ¬ (3 : Fin 5)<1) hj)
      · exact False.elim ((by decide : ¬ (4 : Fin 5)<1) hj)) h2))
    c4725 := cutPPPPNP (fun h0 h1 h2 h3 h4 h5 => h5 (D.lex 1 (by decide) 2 (by
      intro j hj
      fin_cases j
      · exact ⟨fun h => (h0 h).elim,fun h => (h1 h).elim⟩
      · exact ⟨fun h => (h2 h).elim,fun h => (h3 h).elim⟩
      · exact False.elim ((by decide : ¬ (2 : Fin 5)<2) hj)
      · exact False.elim ((by decide : ¬ (3 : Fin 5)<2) hj)
      · exact False.elim ((by decide : ¬ (4 : Fin 5)<2) hj)) h4))
    c4726 := cutPPNNNP (fun h0 h1 h2 h3 h4 h5 => h5 (D.lex 1 (by decide) 2 (by
      intro j hj
      fin_cases j
      · exact ⟨fun h => (h0 h).elim,fun h => (h1 h).elim⟩
      · exact ⟨fun _ => h3,fun _ => h2⟩
      · exact False.elim ((by decide : ¬ (2 : Fin 5)<2) hj)
      · exact False.elim ((by decide : ¬ (3 : Fin 5)<2) hj)
      · exact False.elim ((by decide : ¬ (4 : Fin 5)<2) hj)) h4))
    c4727 := cutNNPPNP (fun h0 h1 h2 h3 h4 h5 => h5 (D.lex 1 (by decide) 2 (by
      intro j hj
      fin_cases j
      · exact ⟨fun _ => h1,fun _ => h0⟩
      · exact ⟨fun h => (h2 h).elim,fun h => (h3 h).elim⟩
      · exact False.elim ((by decide : ¬ (2 : Fin 5)<2) hj)
      · exact False.elim ((by decide : ¬ (3 : Fin 5)<2) hj)
      · exact False.elim ((by decide : ¬ (4 : Fin 5)<2) hj)) h4))
    c4728 := cutNNNNNP (fun h0 h1 h2 h3 h4 h5 => h5 (D.lex 1 (by decide) 2 (by
      intro j hj
      fin_cases j
      · exact ⟨fun _ => h1,fun _ => h0⟩
      · exact ⟨fun _ => h3,fun _ => h2⟩
      · exact False.elim ((by decide : ¬ (2 : Fin 5)<2) hj)
      · exact False.elim ((by decide : ¬ (3 : Fin 5)<2) hj)
      · exact False.elim ((by decide : ¬ (4 : Fin 5)<2) hj)) h4))
    c4730 := cutPPPPNNNP (fun h0 h1 h2 h3 h4 h5 h6 h7 => h7 (D.lex 1 (by decide) 3 (by
      intro j hj
      fin_cases j
      · exact ⟨fun h => (h0 h).elim,fun h => (h1 h).elim⟩
      · exact ⟨fun h => (h2 h).elim,fun h => (h3 h).elim⟩
      · exact ⟨fun _ => h5,fun _ => h4⟩
      · exact False.elim ((by decide : ¬ (3 : Fin 5)<3) hj)
      · exact False.elim ((by decide : ¬ (4 : Fin 5)<3) hj)) h6))
    c4731 := cutPPNNPPNP (fun h0 h1 h2 h3 h4 h5 h6 h7 => h7 (D.lex 1 (by decide) 3 (by
      intro j hj
      fin_cases j
      · exact ⟨fun h => (h0 h).elim,fun h => (h1 h).elim⟩
      · exact ⟨fun _ => h3,fun _ => h2⟩
      · exact ⟨fun h => (h4 h).elim,fun h => (h5 h).elim⟩
      · exact False.elim ((by decide : ¬ (3 : Fin 5)<3) hj)
      · exact False.elim ((by decide : ¬ (4 : Fin 5)<3) hj)) h6))
    c4733 := cutNNPPPPNP (fun h0 h1 h2 h3 h4 h5 h6 h7 => h7 (D.lex 1 (by decide) 3 (by
      intro j hj
      fin_cases j
      · exact ⟨fun _ => h1,fun _ => h0⟩
      · exact ⟨fun h => (h2 h).elim,fun h => (h3 h).elim⟩
      · exact ⟨fun h => (h4 h).elim,fun h => (h5 h).elim⟩
      · exact False.elim ((by decide : ¬ (3 : Fin 5)<3) hj)
      · exact False.elim ((by decide : ¬ (4 : Fin 5)<3) hj)) h6))
    c4735 := cutNNNNPPNP (fun h0 h1 h2 h3 h4 h5 h6 h7 => h7 (D.lex 1 (by decide) 3 (by
      intro j hj
      fin_cases j
      · exact ⟨fun _ => h1,fun _ => h0⟩
      · exact ⟨fun _ => h3,fun _ => h2⟩
      · exact ⟨fun h => (h4 h).elim,fun h => (h5 h).elim⟩
      · exact False.elim ((by decide : ¬ (3 : Fin 5)<3) hj)
      · exact False.elim ((by decide : ¬ (4 : Fin 5)<3) hj)) h6))
    c4738 := cutPPPPPPNNNP (fun h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 => h9 (D.lex 1 (by decide) 4 (by
      intro j hj
      fin_cases j
      · exact ⟨fun h => (h0 h).elim,fun h => (h1 h).elim⟩
      · exact ⟨fun h => (h2 h).elim,fun h => (h3 h).elim⟩
      · exact ⟨fun h => (h4 h).elim,fun h => (h5 h).elim⟩
      · exact ⟨fun _ => h7,fun _ => h6⟩
      · exact False.elim ((by decide : ¬ (4 : Fin 5)<4) hj)) h8))
    c4739 := cutPPPPNNPPNP (fun h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 => h9 (D.lex 1 (by decide) 4 (by
      intro j hj
      fin_cases j
      · exact ⟨fun h => (h0 h).elim,fun h => (h1 h).elim⟩
      · exact ⟨fun h => (h2 h).elim,fun h => (h3 h).elim⟩
      · exact ⟨fun _ => h5,fun _ => h4⟩
      · exact ⟨fun h => (h6 h).elim,fun h => (h7 h).elim⟩
      · exact False.elim ((by decide : ¬ (4 : Fin 5)<4) hj)) h8))
  }

end Cached8101.FW71Trace
