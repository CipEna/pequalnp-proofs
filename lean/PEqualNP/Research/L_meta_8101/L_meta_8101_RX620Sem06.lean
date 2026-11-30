import PEqualNP.Research.L_meta_8101.L_meta_8101_RX620Value
namespace Cached8101.RX620Trace
open RecipSix
set_option maxRecDepth 8000
set_option linter.unusedVariables false
theorem rules12 (D : Diagram false false) : Input12 (value D) := by
  classical
  exact {
    c2352 := cutNP (fun h0 h1 => h1 h0.1)
    c2355 := cutNP (fun h0 h1 => h1 h0.1)
    c2357 := cutNP (fun h0 h1 => h1 h0.2.2)
    c2358 := cutNP (fun h0 h1 => h1 h0.1)
    c2360 := cutNP (fun h0 h1 => h1 h0.2.2)
    c2361 := cutNP (fun h0 h1 => h1 h0.1)
    c2363 := cutNP (fun h0 h1 => h1 h0.2.2)
    c2364 := cutNP (fun h0 h1 => h1 h0.1)
    c2367 := RecipSix.row D 4 6 (by decide)
    c2368 := cutNP (fun h0 h1 => h1 h0.1)
    c2371 := cutNP (fun h0 h1 => h1 h0.1)
    c2373 := cutNP (fun h0 h1 => h1 h0.2.2)
    c2374 := cutNP (fun h0 h1 => h1 h0.1)
    c2376 := cutNP (fun h0 h1 => h1 h0.2.2)
    c2377 := cutNP (fun h0 h1 => h1 h0.1)
    c2379 := cutNP (fun h0 h1 => h1 h0.2.2)
    c2380 := cutNP (fun h0 h1 => h1 h0.1)
    c2383 := RecipSix.row D 4 7 (by decide)
    c2384 := cutNNN (fun h0 h1 h2 => PeerSix.capacityCut {0,1,2} (D.width 5) (by decide) (by simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]; exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,h0⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h1⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h2⟩⟩))
    c2390 := cutNNN (fun h0 h1 h2 => PeerSix.capacityCut {1,2,3} (D.width 5) (by decide) (by simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]; exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,h0⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h1⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h2⟩⟩))
    c2394 := cutNP (fun h0 h1 => h1 h0.1)
    c2395 := cutNNP (fun h0 h1 h2 => h2 (h0.2 0 (by decide) h1))
    c2396 := cutNNP (fun h0 h1 h2 => h2 (h0.2 1 (by decide) h1))
    c2402 := cutNP (fun h0 h1 => h1 h0.1)
    c2403 := cutNNP (fun h0 h1 h2 => h2 (h0.2 0 (by decide) h1))
    c2404 := cutNNP (fun h0 h1 h2 => h2 (h0.2 1 (by decide) h1))
    c2405 := cutNNP (fun h0 h1 h2 => h2 (h0.2 2 (by decide) h1))
    c2406 := cutNNP (fun h0 h1 h2 => h2 (h0.2 3 (by decide) h1))
    c2407 := cutNNP (fun h0 h1 h2 => h2 (h0.2 4 (by decide) h1))
    c2410 := cutNP (fun h0 h1 => h1 h0.1)
    c2411 := cutNNP (fun h0 h1 h2 => h2 (h0.2 0 (by decide) h1))
    c2412 := cutNNP (fun h0 h1 h2 => h2 (h0.2 1 (by decide) h1))
    c2413 := cutNNP (fun h0 h1 h2 => h2 (h0.2 2 (by decide) h1))
    c2414 := cutNNP (fun h0 h1 h2 => h2 (h0.2 3 (by decide) h1))
    c2415 := cutNNP (fun h0 h1 h2 => h2 (h0.2 4 (by decide) h1))
    c2418 := cutNP (fun h0 h1 => h1 h0.1)
    c2419 := cutNNP (fun h0 h1 h2 => h2 (h0.2 0 (by decide) h1))
    c2420 := cutNNP (fun h0 h1 h2 => h2 (h0.2 1 (by decide) h1))
    c2421 := cutNNP (fun h0 h1 h2 => h2 (h0.2 2 (by decide) h1))
    c2422 := cutNNP (fun h0 h1 h2 => h2 (h0.2 3 (by decide) h1))
    c2423 := cutNNP (fun h0 h1 h2 => h2 (h0.2 4 (by decide) h1))
    c2426 := cutNP (fun h0 h1 => h1 h0.1)
    c2434 := RecipSix.routes D 5 (by decide)
    c2435 := cutNP (fun h0 h1 => h1 h0.1)
    c2436 := cutNN (fun h0 h1 => h0.2.1 h1)
    c2438 := cutNP (fun h0 h1 => h1 h0.1)
    c2439 := cutNN (fun h0 h1 => h0.2.1 h1)
    c2440 := cutNP (fun h0 h1 => h1 h0.2.2)
    c2441 := cutNP (fun h0 h1 => h1 h0.1)
    c2442 := cutNN (fun h0 h1 => h0.2.1 h1)
    c2443 := cutNP (fun h0 h1 => h1 h0.2.2)
    c2444 := cutNP (fun h0 h1 => h1 h0.1)
    c2445 := cutNN (fun h0 h1 => h0.2.1 h1)
    c2446 := cutNP (fun h0 h1 => h1 h0.2.2)
    c2449 := cutNP (fun h0 h1 => h1 h0.2.2)
    c2450 := RecipSix.row D 5 0 (by decide)
    c2451 := cutNP (fun h0 h1 => h1 h0.1)
    c2452 := cutNN (fun h0 h1 => h0.2.1 h1)
    c2454 := cutNP (fun h0 h1 => h1 h0.1)
    c2455 := cutNN (fun h0 h1 => h0.2.1 h1)
    c2456 := cutNP (fun h0 h1 => h1 h0.2.2)
    c2457 := cutNP (fun h0 h1 => h1 h0.1)
    c2458 := cutNN (fun h0 h1 => h0.2.1 h1)
    c2459 := cutNP (fun h0 h1 => h1 h0.2.2)
    c2460 := cutNP (fun h0 h1 => h1 h0.1)
    c2462 := cutNP (fun h0 h1 => h1 h0.2.2)
    c2465 := cutNP (fun h0 h1 => h1 h0.2.2)
    c2466 := RecipSix.row D 5 1 (by decide)
    c2467 := cutNP (fun h0 h1 => h1 h0.1)
    c2468 := cutNN (fun h0 h1 => h0.2.1 h1)
    c2470 := cutNP (fun h0 h1 => h1 h0.1)
    c2471 := cutNN (fun h0 h1 => h0.2.1 h1)
    c2472 := cutNP (fun h0 h1 => h1 h0.2.2)
    c2473 := cutNP (fun h0 h1 => h1 h0.1)
    c2474 := cutNN (fun h0 h1 => h0.2.1 h1)
    c2475 := cutNP (fun h0 h1 => h1 h0.2.2)
    c2476 := cutNP (fun h0 h1 => h1 h0.1)
    c2477 := cutNN (fun h0 h1 => h0.2.1 h1)
    c2478 := cutNP (fun h0 h1 => h1 h0.2.2)
    c2481 := cutNP (fun h0 h1 => h1 h0.2.2)
  }
theorem rules13 (D : Diagram false false) : Input13 (value D) := by
  classical
  exact {
    c2482 := RecipSix.row D 5 2 (by decide)
    c2483 := cutNP (fun h0 h1 => h1 h0.1)
    c2484 := cutNN (fun h0 h1 => h0.2.1 h1)
    c2486 := cutNP (fun h0 h1 => h1 h0.1)
    c2487 := cutNN (fun h0 h1 => h0.2.1 h1)
    c2488 := cutNP (fun h0 h1 => h1 h0.2.2)
    c2489 := cutNP (fun h0 h1 => h1 h0.1)
    c2490 := cutNN (fun h0 h1 => h0.2.1 h1)
    c2491 := cutNP (fun h0 h1 => h1 h0.2.2)
    c2492 := cutNP (fun h0 h1 => h1 h0.1)
    c2493 := cutNN (fun h0 h1 => h0.2.1 h1)
    c2494 := cutNP (fun h0 h1 => h1 h0.2.2)
    c2497 := cutNP (fun h0 h1 => h1 h0.2.2)
    c2498 := RecipSix.row D 5 3 (by decide)
    c2499 := cutNP (fun h0 h1 => h1 h0.1)
    c2500 := cutNN (fun h0 h1 => h0.2.1 h1)
    c2502 := cutNP (fun h0 h1 => h1 h0.1)
    c2503 := cutNN (fun h0 h1 => h0.2.1 h1)
    c2505 := cutNP (fun h0 h1 => h1 h0.1)
    c2506 := cutNN (fun h0 h1 => h0.2.1 h1)
    c2507 := cutNP (fun h0 h1 => h1 h0.2.2)
    c2508 := cutNP (fun h0 h1 => h1 h0.1)
    c2509 := cutNN (fun h0 h1 => h0.2.1 h1)
    c2510 := cutNP (fun h0 h1 => h1 h0.2.2)
    c2513 := cutNP (fun h0 h1 => h1 h0.2.2)
    c2514 := RecipSix.row D 5 4 (by decide)
    c2515 := cutNP (fun h0 h1 => h1 h0.1)
    c2518 := cutNP (fun h0 h1 => h1 h0.1)
    c2520 := cutNP (fun h0 h1 => h1 h0.2.2)
    c2521 := cutNP (fun h0 h1 => h1 h0.1)
    c2523 := cutNP (fun h0 h1 => h1 h0.2.2)
    c2526 := cutNP (fun h0 h1 => h1 h0.2.2)
    c2527 := cutNP (fun h0 h1 => h1 h0.1)
    c2530 := RecipSix.row D 5 6 (by decide)
    c2531 := cutNP (fun h0 h1 => h1 h0.1)
    c2534 := cutNP (fun h0 h1 => h1 h0.1)
    c2536 := cutNP (fun h0 h1 => h1 h0.2.2)
    c2537 := cutNP (fun h0 h1 => h1 h0.1)
    c2539 := cutNP (fun h0 h1 => h1 h0.2.2)
    c2542 := cutNP (fun h0 h1 => h1 h0.2.2)
    c2543 := cutNP (fun h0 h1 => h1 h0.1)
    c2546 := RecipSix.row D 5 7 (by decide)
    c2547 := cutNP (fun h0 h1 => h1 (D.lex 0 (by decide) 0 (by
      intro j hj
      fin_cases j
      · exact False.elim ((by decide : ¬ (0 : Fin 5)<0) hj)
      · exact False.elim ((by decide : ¬ (1 : Fin 5)<0) hj)
      · exact False.elim ((by decide : ¬ (2 : Fin 5)<0) hj)
      · exact False.elim ((by decide : ¬ (3 : Fin 5)<0) hj)
      · exact False.elim ((by decide : ¬ (4 : Fin 5)<0) hj)) h0))
    c2549 := cutNNNP (fun h0 h1 h2 h3 => h3 (D.lex 0 (by decide) 1 (by
      intro j hj
      fin_cases j
      · exact ⟨fun _ => h1,fun _ => h0⟩
      · exact False.elim ((by decide : ¬ (1 : Fin 5)<1) hj)
      · exact False.elim ((by decide : ¬ (2 : Fin 5)<1) hj)
      · exact False.elim ((by decide : ¬ (3 : Fin 5)<1) hj)
      · exact False.elim ((by decide : ¬ (4 : Fin 5)<1) hj)) h2))
    c2552 := cutNNPPNP (fun h0 h1 h2 h3 h4 h5 => h5 (D.lex 0 (by decide) 2 (by
      intro j hj
      fin_cases j
      · exact ⟨fun _ => h1,fun _ => h0⟩
      · exact ⟨fun h => (h2 h).elim,fun h => (h3 h).elim⟩
      · exact False.elim ((by decide : ¬ (2 : Fin 5)<2) hj)
      · exact False.elim ((by decide : ¬ (3 : Fin 5)<2) hj)
      · exact False.elim ((by decide : ¬ (4 : Fin 5)<2) hj)) h4))
    c2558 := cutNNPPPPNP (fun h0 h1 h2 h3 h4 h5 h6 h7 => h7 (D.lex 0 (by decide) 3 (by
      intro j hj
      fin_cases j
      · exact ⟨fun _ => h1,fun _ => h0⟩
      · exact ⟨fun h => (h2 h).elim,fun h => (h3 h).elim⟩
      · exact ⟨fun h => (h4 h).elim,fun h => (h5 h).elim⟩
      · exact False.elim ((by decide : ¬ (3 : Fin 5)<3) hj)
      · exact False.elim ((by decide : ¬ (4 : Fin 5)<3) hj)) h6))
    c2578 := cutNP (fun h0 h1 => h1 (D.lex 1 (by decide) 0 (by
      intro j hj
      fin_cases j
      · exact False.elim ((by decide : ¬ (0 : Fin 5)<0) hj)
      · exact False.elim ((by decide : ¬ (1 : Fin 5)<0) hj)
      · exact False.elim ((by decide : ¬ (2 : Fin 5)<0) hj)
      · exact False.elim ((by decide : ¬ (3 : Fin 5)<0) hj)
      · exact False.elim ((by decide : ¬ (4 : Fin 5)<0) hj)) h0))
    c2579 := cutPPNP (fun h0 h1 h2 h3 => h3 (D.lex 1 (by decide) 1 (by
      intro j hj
      fin_cases j
      · exact ⟨fun h => (h0 h).elim,fun h => (h1 h).elim⟩
      · exact False.elim ((by decide : ¬ (1 : Fin 5)<1) hj)
      · exact False.elim ((by decide : ¬ (2 : Fin 5)<1) hj)
      · exact False.elim ((by decide : ¬ (3 : Fin 5)<1) hj)
      · exact False.elim ((by decide : ¬ (4 : Fin 5)<1) hj)) h2))
    c2580 := cutNNNP (fun h0 h1 h2 h3 => h3 (D.lex 1 (by decide) 1 (by
      intro j hj
      fin_cases j
      · exact ⟨fun _ => h1,fun _ => h0⟩
      · exact False.elim ((by decide : ¬ (1 : Fin 5)<1) hj)
      · exact False.elim ((by decide : ¬ (2 : Fin 5)<1) hj)
      · exact False.elim ((by decide : ¬ (3 : Fin 5)<1) hj)
      · exact False.elim ((by decide : ¬ (4 : Fin 5)<1) hj)) h2))
    c2582 := cutPPNNNP (fun h0 h1 h2 h3 h4 h5 => h5 (D.lex 1 (by decide) 2 (by
      intro j hj
      fin_cases j
      · exact ⟨fun h => (h0 h).elim,fun h => (h1 h).elim⟩
      · exact ⟨fun _ => h3,fun _ => h2⟩
      · exact False.elim ((by decide : ¬ (2 : Fin 5)<2) hj)
      · exact False.elim ((by decide : ¬ (3 : Fin 5)<2) hj)
      · exact False.elim ((by decide : ¬ (4 : Fin 5)<2) hj)) h4))
    c2583 := cutNNPPNP (fun h0 h1 h2 h3 h4 h5 => h5 (D.lex 1 (by decide) 2 (by
      intro j hj
      fin_cases j
      · exact ⟨fun _ => h1,fun _ => h0⟩
      · exact ⟨fun h => (h2 h).elim,fun h => (h3 h).elim⟩
      · exact False.elim ((by decide : ¬ (2 : Fin 5)<2) hj)
      · exact False.elim ((by decide : ¬ (3 : Fin 5)<2) hj)
      · exact False.elim ((by decide : ¬ (4 : Fin 5)<2) hj)) h4))
    c2587 := cutPPNNPPNP (fun h0 h1 h2 h3 h4 h5 h6 h7 => h7 (D.lex 1 (by decide) 3 (by
      intro j hj
      fin_cases j
      · exact ⟨fun h => (h0 h).elim,fun h => (h1 h).elim⟩
      · exact ⟨fun _ => h3,fun _ => h2⟩
      · exact ⟨fun h => (h4 h).elim,fun h => (h5 h).elim⟩
      · exact False.elim ((by decide : ¬ (3 : Fin 5)<3) hj)
      · exact False.elim ((by decide : ¬ (4 : Fin 5)<3) hj)) h6))
    c2589 := cutNNPPPPNP (fun h0 h1 h2 h3 h4 h5 h6 h7 => h7 (D.lex 1 (by decide) 3 (by
      intro j hj
      fin_cases j
      · exact ⟨fun _ => h1,fun _ => h0⟩
      · exact ⟨fun h => (h2 h).elim,fun h => (h3 h).elim⟩
      · exact ⟨fun h => (h4 h).elim,fun h => (h5 h).elim⟩
      · exact False.elim ((by decide : ¬ (3 : Fin 5)<3) hj)
      · exact False.elim ((by decide : ¬ (4 : Fin 5)<3) hj)) h6))
    c2609 := cutNP (fun h0 h1 => h1 (D.lex 2 (by decide) 0 (by
      intro j hj
      fin_cases j
      · exact False.elim ((by decide : ¬ (0 : Fin 5)<0) hj)
      · exact False.elim ((by decide : ¬ (1 : Fin 5)<0) hj)
      · exact False.elim ((by decide : ¬ (2 : Fin 5)<0) hj)
      · exact False.elim ((by decide : ¬ (3 : Fin 5)<0) hj)
      · exact False.elim ((by decide : ¬ (4 : Fin 5)<0) hj)) h0))
    c2610 := cutPPNP (fun h0 h1 h2 h3 => h3 (D.lex 2 (by decide) 1 (by
      intro j hj
      fin_cases j
      · exact ⟨fun h => (h0 h).elim,fun h => (h1 h).elim⟩
      · exact False.elim ((by decide : ¬ (1 : Fin 5)<1) hj)
      · exact False.elim ((by decide : ¬ (2 : Fin 5)<1) hj)
      · exact False.elim ((by decide : ¬ (3 : Fin 5)<1) hj)
      · exact False.elim ((by decide : ¬ (4 : Fin 5)<1) hj)) h2))
    c2611 := cutNNNP (fun h0 h1 h2 h3 => h3 (D.lex 2 (by decide) 1 (by
      intro j hj
      fin_cases j
      · exact ⟨fun _ => h1,fun _ => h0⟩
      · exact False.elim ((by decide : ¬ (1 : Fin 5)<1) hj)
      · exact False.elim ((by decide : ¬ (2 : Fin 5)<1) hj)
      · exact False.elim ((by decide : ¬ (3 : Fin 5)<1) hj)
      · exact False.elim ((by decide : ¬ (4 : Fin 5)<1) hj)) h2))
    c2612 := cutPPPPNP (fun h0 h1 h2 h3 h4 h5 => h5 (D.lex 2 (by decide) 2 (by
      intro j hj
      fin_cases j
      · exact ⟨fun h => (h0 h).elim,fun h => (h1 h).elim⟩
      · exact ⟨fun h => (h2 h).elim,fun h => (h3 h).elim⟩
      · exact False.elim ((by decide : ¬ (2 : Fin 5)<2) hj)
      · exact False.elim ((by decide : ¬ (3 : Fin 5)<2) hj)
      · exact False.elim ((by decide : ¬ (4 : Fin 5)<2) hj)) h4))
    c2613 := cutPPNNNP (fun h0 h1 h2 h3 h4 h5 => h5 (D.lex 2 (by decide) 2 (by
      intro j hj
      fin_cases j
      · exact ⟨fun h => (h0 h).elim,fun h => (h1 h).elim⟩
      · exact ⟨fun _ => h3,fun _ => h2⟩
      · exact False.elim ((by decide : ¬ (2 : Fin 5)<2) hj)
      · exact False.elim ((by decide : ¬ (3 : Fin 5)<2) hj)
      · exact False.elim ((by decide : ¬ (4 : Fin 5)<2) hj)) h4))
    c2614 := cutNNPPNP (fun h0 h1 h2 h3 h4 h5 => h5 (D.lex 2 (by decide) 2 (by
      intro j hj
      fin_cases j
      · exact ⟨fun _ => h1,fun _ => h0⟩
      · exact ⟨fun h => (h2 h).elim,fun h => (h3 h).elim⟩
      · exact False.elim ((by decide : ¬ (2 : Fin 5)<2) hj)
      · exact False.elim ((by decide : ¬ (3 : Fin 5)<2) hj)
      · exact False.elim ((by decide : ¬ (4 : Fin 5)<2) hj)) h4))
    c2618 := cutPPNNPPNP (fun h0 h1 h2 h3 h4 h5 h6 h7 => h7 (D.lex 2 (by decide) 3 (by
      intro j hj
      fin_cases j
      · exact ⟨fun h => (h0 h).elim,fun h => (h1 h).elim⟩
      · exact ⟨fun _ => h3,fun _ => h2⟩
      · exact ⟨fun h => (h4 h).elim,fun h => (h5 h).elim⟩
      · exact False.elim ((by decide : ¬ (3 : Fin 5)<3) hj)
      · exact False.elim ((by decide : ¬ (4 : Fin 5)<3) hj)) h6))
    c2620 := cutNNPPPPNP (fun h0 h1 h2 h3 h4 h5 h6 h7 => h7 (D.lex 2 (by decide) 3 (by
      intro j hj
      fin_cases j
      · exact ⟨fun _ => h1,fun _ => h0⟩
      · exact ⟨fun h => (h2 h).elim,fun h => (h3 h).elim⟩
      · exact ⟨fun h => (h4 h).elim,fun h => (h5 h).elim⟩
      · exact False.elim ((by decide : ¬ (3 : Fin 5)<3) hj)
      · exact False.elim ((by decide : ¬ (4 : Fin 5)<3) hj)) h6))
    c2640 := cutNP (fun h0 h1 => h1 (D.lex 3 (by decide) 0 (by
      intro j hj
      fin_cases j
      · exact False.elim ((by decide : ¬ (0 : Fin 5)<0) hj)
      · exact False.elim ((by decide : ¬ (1 : Fin 5)<0) hj)
      · exact False.elim ((by decide : ¬ (2 : Fin 5)<0) hj)
      · exact False.elim ((by decide : ¬ (3 : Fin 5)<0) hj)
      · exact False.elim ((by decide : ¬ (4 : Fin 5)<0) hj)) h0))
    c2641 := cutPPNP (fun h0 h1 h2 h3 => h3 (D.lex 3 (by decide) 1 (by
      intro j hj
      fin_cases j
      · exact ⟨fun h => (h0 h).elim,fun h => (h1 h).elim⟩
      · exact False.elim ((by decide : ¬ (1 : Fin 5)<1) hj)
      · exact False.elim ((by decide : ¬ (2 : Fin 5)<1) hj)
      · exact False.elim ((by decide : ¬ (3 : Fin 5)<1) hj)
      · exact False.elim ((by decide : ¬ (4 : Fin 5)<1) hj)) h2))
    c2642 := cutNNNP (fun h0 h1 h2 h3 => h3 (D.lex 3 (by decide) 1 (by
      intro j hj
      fin_cases j
      · exact ⟨fun _ => h1,fun _ => h0⟩
      · exact False.elim ((by decide : ¬ (1 : Fin 5)<1) hj)
      · exact False.elim ((by decide : ¬ (2 : Fin 5)<1) hj)
      · exact False.elim ((by decide : ¬ (3 : Fin 5)<1) hj)
      · exact False.elim ((by decide : ¬ (4 : Fin 5)<1) hj)) h2))
    c2643 := cutPPPPNP (fun h0 h1 h2 h3 h4 h5 => h5 (D.lex 3 (by decide) 2 (by
      intro j hj
      fin_cases j
      · exact ⟨fun h => (h0 h).elim,fun h => (h1 h).elim⟩
      · exact ⟨fun h => (h2 h).elim,fun h => (h3 h).elim⟩
      · exact False.elim ((by decide : ¬ (2 : Fin 5)<2) hj)
      · exact False.elim ((by decide : ¬ (3 : Fin 5)<2) hj)
      · exact False.elim ((by decide : ¬ (4 : Fin 5)<2) hj)) h4))
    c2644 := cutPPNNNP (fun h0 h1 h2 h3 h4 h5 => h5 (D.lex 3 (by decide) 2 (by
      intro j hj
      fin_cases j
      · exact ⟨fun h => (h0 h).elim,fun h => (h1 h).elim⟩
      · exact ⟨fun _ => h3,fun _ => h2⟩
      · exact False.elim ((by decide : ¬ (2 : Fin 5)<2) hj)
      · exact False.elim ((by decide : ¬ (3 : Fin 5)<2) hj)
      · exact False.elim ((by decide : ¬ (4 : Fin 5)<2) hj)) h4))
    c2645 := cutNNPPNP (fun h0 h1 h2 h3 h4 h5 => h5 (D.lex 3 (by decide) 2 (by
      intro j hj
      fin_cases j
      · exact ⟨fun _ => h1,fun _ => h0⟩
      · exact ⟨fun h => (h2 h).elim,fun h => (h3 h).elim⟩
      · exact False.elim ((by decide : ¬ (2 : Fin 5)<2) hj)
      · exact False.elim ((by decide : ¬ (3 : Fin 5)<2) hj)
      · exact False.elim ((by decide : ¬ (4 : Fin 5)<2) hj)) h4))
    c2648 := cutPPPPNNNP (fun h0 h1 h2 h3 h4 h5 h6 h7 => h7 (D.lex 3 (by decide) 3 (by
      intro j hj
      fin_cases j
      · exact ⟨fun h => (h0 h).elim,fun h => (h1 h).elim⟩
      · exact ⟨fun h => (h2 h).elim,fun h => (h3 h).elim⟩
      · exact ⟨fun _ => h5,fun _ => h4⟩
      · exact False.elim ((by decide : ¬ (3 : Fin 5)<3) hj)
      · exact False.elim ((by decide : ¬ (4 : Fin 5)<3) hj)) h6))
    c2649 := cutPPNNPPNP (fun h0 h1 h2 h3 h4 h5 h6 h7 => h7 (D.lex 3 (by decide) 3 (by
      intro j hj
      fin_cases j
      · exact ⟨fun h => (h0 h).elim,fun h => (h1 h).elim⟩
      · exact ⟨fun _ => h3,fun _ => h2⟩
      · exact ⟨fun h => (h4 h).elim,fun h => (h5 h).elim⟩
      · exact False.elim ((by decide : ¬ (3 : Fin 5)<3) hj)
      · exact False.elim ((by decide : ¬ (4 : Fin 5)<3) hj)) h6))
    c2651 := cutNNPPPPNP (fun h0 h1 h2 h3 h4 h5 h6 h7 => h7 (D.lex 3 (by decide) 3 (by
      intro j hj
      fin_cases j
      · exact ⟨fun _ => h1,fun _ => h0⟩
      · exact ⟨fun h => (h2 h).elim,fun h => (h3 h).elim⟩
      · exact ⟨fun h => (h4 h).elim,fun h => (h5 h).elim⟩
      · exact False.elim ((by decide : ¬ (3 : Fin 5)<3) hj)
      · exact False.elim ((by decide : ¬ (4 : Fin 5)<3) hj)) h6))
    c2671 := cutNP (fun h0 h1 => h1 (D.lex 4 (by decide) 0 (by
      intro j hj
      fin_cases j
      · exact False.elim ((by decide : ¬ (0 : Fin 5)<0) hj)
      · exact False.elim ((by decide : ¬ (1 : Fin 5)<0) hj)
      · exact False.elim ((by decide : ¬ (2 : Fin 5)<0) hj)
      · exact False.elim ((by decide : ¬ (3 : Fin 5)<0) hj)
      · exact False.elim ((by decide : ¬ (4 : Fin 5)<0) hj)) h0))
    c2672 := cutPPNP (fun h0 h1 h2 h3 => h3 (D.lex 4 (by decide) 1 (by
      intro j hj
      fin_cases j
      · exact ⟨fun h => (h0 h).elim,fun h => (h1 h).elim⟩
      · exact False.elim ((by decide : ¬ (1 : Fin 5)<1) hj)
      · exact False.elim ((by decide : ¬ (2 : Fin 5)<1) hj)
      · exact False.elim ((by decide : ¬ (3 : Fin 5)<1) hj)
      · exact False.elim ((by decide : ¬ (4 : Fin 5)<1) hj)) h2))
    c2674 := cutPPPPNP (fun h0 h1 h2 h3 h4 h5 => h5 (D.lex 4 (by decide) 2 (by
      intro j hj
      fin_cases j
      · exact ⟨fun h => (h0 h).elim,fun h => (h1 h).elim⟩
      · exact ⟨fun h => (h2 h).elim,fun h => (h3 h).elim⟩
      · exact False.elim ((by decide : ¬ (2 : Fin 5)<2) hj)
      · exact False.elim ((by decide : ¬ (3 : Fin 5)<2) hj)
      · exact False.elim ((by decide : ¬ (4 : Fin 5)<2) hj)) h4))
    c2675 := cutPPNNNP (fun h0 h1 h2 h3 h4 h5 => h5 (D.lex 4 (by decide) 2 (by
      intro j hj
      fin_cases j
      · exact ⟨fun h => (h0 h).elim,fun h => (h1 h).elim⟩
      · exact ⟨fun _ => h3,fun _ => h2⟩
      · exact False.elim ((by decide : ¬ (2 : Fin 5)<2) hj)
      · exact False.elim ((by decide : ¬ (3 : Fin 5)<2) hj)
      · exact False.elim ((by decide : ¬ (4 : Fin 5)<2) hj)) h4))
    c2679 := cutPPPPNNNP (fun h0 h1 h2 h3 h4 h5 h6 h7 => h7 (D.lex 4 (by decide) 3 (by
      intro j hj
      fin_cases j
      · exact ⟨fun h => (h0 h).elim,fun h => (h1 h).elim⟩
      · exact ⟨fun h => (h2 h).elim,fun h => (h3 h).elim⟩
      · exact ⟨fun _ => h5,fun _ => h4⟩
      · exact False.elim ((by decide : ¬ (3 : Fin 5)<3) hj)
      · exact False.elim ((by decide : ¬ (4 : Fin 5)<3) hj)) h6))
    c2680 := cutPPNNPPNP (fun h0 h1 h2 h3 h4 h5 h6 h7 => h7 (D.lex 4 (by decide) 3 (by
      intro j hj
      fin_cases j
      · exact ⟨fun h => (h0 h).elim,fun h => (h1 h).elim⟩
      · exact ⟨fun _ => h3,fun _ => h2⟩
      · exact ⟨fun h => (h4 h).elim,fun h => (h5 h).elim⟩
      · exact False.elim ((by decide : ¬ (3 : Fin 5)<3) hj)
      · exact False.elim ((by decide : ¬ (4 : Fin 5)<3) hj)) h6))
    c2702 := fun h => (Finset.notMem_empty _ (α:=P)) (by simpa only [(D.missing rfl).1] using (show 0∈D.hold 4 from h))
    c2703 := fun h => (Finset.notMem_empty _ (α:=P)) (by simpa only [(D.missing rfl).2] using (show 0∈D.miss 4 from h))
    c2704 := fun h => (Finset.notMem_empty _ (α:=P)) (by simpa only [(D.missing rfl).1] using (show 1∈D.hold 4 from h))
    c2705 := fun h => (Finset.notMem_empty _ (α:=P)) (by simpa only [(D.missing rfl).2] using (show 1∈D.miss 4 from h))
  }

end Cached8101.RX620Trace
