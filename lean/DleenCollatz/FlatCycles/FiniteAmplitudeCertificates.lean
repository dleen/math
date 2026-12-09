import DleenCollatz.FlatCycles.FiniteAmplitude

/-! # The individual-period amplitude certificates through odd period 65536 -/
namespace Collatz.FlatCycles.FiniteAmplitude
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem block_0 : checkRange 307 1024 = true := by decide +kernel

private theorem block_1 : checkRange 1331 1024 = true := by decide +kernel

private theorem block_2 : checkRange 2355 1024 = true := by decide +kernel

private theorem block_3 : checkRange 3379 1024 = true := by decide +kernel

private theorem block_4 : checkRange 4403 1024 = true := by decide +kernel

private theorem block_5 : checkRange 5427 1024 = true := by decide +kernel

private theorem block_6 : checkRange 6451 1024 = true := by decide +kernel

private theorem block_7 : checkRange 7475 1024 = true := by decide +kernel

private theorem block_8 : checkRange 8499 1024 = true := by decide +kernel

private theorem block_9 : checkRange 9523 1024 = true := by decide +kernel

private theorem block_10 : checkRange 10547 1024 = true := by decide +kernel

private theorem block_11 : checkRange 11571 1024 = true := by decide +kernel

private theorem block_12 : checkRange 12595 1024 = true := by decide +kernel

private theorem block_13 : checkRange 13619 1024 = true := by decide +kernel

private theorem block_14 : checkRange 14643 1024 = true := by decide +kernel

private theorem block_15 : checkRange 15667 1024 = true := by decide +kernel

private theorem block_16 : checkRange 16691 1024 = true := by decide +kernel

private theorem block_17 : checkRange 17715 1024 = true := by decide +kernel

private theorem block_18 : checkRange 18739 1024 = true := by decide +kernel

private theorem block_19 : checkRange 19763 1024 = true := by decide +kernel

private theorem block_20 : checkRange 20787 1024 = true := by decide +kernel

private theorem block_21 : checkRange 21811 1024 = true := by decide +kernel

private theorem block_22 : checkRange 22835 1024 = true := by decide +kernel

private theorem block_23 : checkRange 23859 1024 = true := by decide +kernel

private theorem block_24 : checkRange 24883 1024 = true := by decide +kernel

private theorem block_25 : checkRange 25907 1024 = true := by decide +kernel

private theorem block_26 : checkRange 26931 1024 = true := by decide +kernel

private theorem block_27 : checkRange 27955 1024 = true := by decide +kernel

private theorem block_28 : checkRange 28979 1024 = true := by decide +kernel

private theorem block_29 : checkRange 30003 1024 = true := by decide +kernel

private theorem block_30 : checkRange 31027 1024 = true := by decide +kernel

private theorem block_31 : checkRange 32051 1024 = true := by decide +kernel

private theorem block_32 : checkRange 33075 1024 = true := by decide +kernel

private theorem block_33 : checkRange 34099 1024 = true := by decide +kernel

private theorem block_34 : checkRange 35123 1024 = true := by decide +kernel

private theorem block_35 : checkRange 36147 1024 = true := by decide +kernel

private theorem block_36 : checkRange 37171 1024 = true := by decide +kernel

private theorem block_37 : checkRange 38195 1024 = true := by decide +kernel

private theorem block_38 : checkRange 39219 1024 = true := by decide +kernel

private theorem block_39 : checkRange 40243 1024 = true := by decide +kernel

private theorem block_40 : checkRange 41267 1024 = true := by decide +kernel

private theorem block_41 : checkRange 42291 1024 = true := by decide +kernel

private theorem block_42 : checkRange 43315 1024 = true := by decide +kernel

private theorem block_43 : checkRange 44339 1024 = true := by decide +kernel

private theorem block_44 : checkRange 45363 1024 = true := by decide +kernel

private theorem block_45 : checkRange 46387 1024 = true := by decide +kernel

private theorem block_46 : checkRange 47411 1024 = true := by decide +kernel

private theorem block_47 : checkRange 48435 1024 = true := by decide +kernel

private theorem block_48 : checkRange 49459 1024 = true := by decide +kernel

private theorem block_49 : checkRange 50483 1024 = true := by decide +kernel

private theorem block_50 : checkRange 51507 1024 = true := by decide +kernel

private theorem block_51 : checkRange 52531 1024 = true := by decide +kernel

private theorem block_52 : checkRange 53555 1024 = true := by decide +kernel

private theorem block_53 : checkRange 54579 1024 = true := by decide +kernel

private theorem block_54 : checkRange 55603 1024 = true := by decide +kernel

private theorem block_55 : checkRange 56627 1024 = true := by decide +kernel

private theorem block_56 : checkRange 57651 1024 = true := by decide +kernel

private theorem block_57 : checkRange 58675 1024 = true := by decide +kernel

private theorem block_58 : checkRange 59699 1024 = true := by decide +kernel

private theorem block_59 : checkRange 60723 1024 = true := by decide +kernel

private theorem block_60 : checkRange 61747 1024 = true := by decide +kernel

private theorem block_61 : checkRange 62771 1024 = true := by decide +kernel

private theorem block_62 : checkRange 63795 1024 = true := by decide +kernel

private theorem block_63 : checkRange 64819 718 = true := by decide +kernel

/-- Every one of the 65230 individual periods has an accepted arithmetic certificate. -/
theorem all_individual_certificates {R : ℕ} (hlo : 307 ≤ R) (hhi : R ≤ 65536) : Accepted R := by
  by_cases h0 : R < 1331
  · exact checkRange_sound 307 1024 block_0 R (by omega) h0
  by_cases h1 : R < 2355
  · exact checkRange_sound 1331 1024 block_1 R (by omega) h1
  by_cases h2 : R < 3379
  · exact checkRange_sound 2355 1024 block_2 R (by omega) h2
  by_cases h3 : R < 4403
  · exact checkRange_sound 3379 1024 block_3 R (by omega) h3
  by_cases h4 : R < 5427
  · exact checkRange_sound 4403 1024 block_4 R (by omega) h4
  by_cases h5 : R < 6451
  · exact checkRange_sound 5427 1024 block_5 R (by omega) h5
  by_cases h6 : R < 7475
  · exact checkRange_sound 6451 1024 block_6 R (by omega) h6
  by_cases h7 : R < 8499
  · exact checkRange_sound 7475 1024 block_7 R (by omega) h7
  by_cases h8 : R < 9523
  · exact checkRange_sound 8499 1024 block_8 R (by omega) h8
  by_cases h9 : R < 10547
  · exact checkRange_sound 9523 1024 block_9 R (by omega) h9
  by_cases h10 : R < 11571
  · exact checkRange_sound 10547 1024 block_10 R (by omega) h10
  by_cases h11 : R < 12595
  · exact checkRange_sound 11571 1024 block_11 R (by omega) h11
  by_cases h12 : R < 13619
  · exact checkRange_sound 12595 1024 block_12 R (by omega) h12
  by_cases h13 : R < 14643
  · exact checkRange_sound 13619 1024 block_13 R (by omega) h13
  by_cases h14 : R < 15667
  · exact checkRange_sound 14643 1024 block_14 R (by omega) h14
  by_cases h15 : R < 16691
  · exact checkRange_sound 15667 1024 block_15 R (by omega) h15
  by_cases h16 : R < 17715
  · exact checkRange_sound 16691 1024 block_16 R (by omega) h16
  by_cases h17 : R < 18739
  · exact checkRange_sound 17715 1024 block_17 R (by omega) h17
  by_cases h18 : R < 19763
  · exact checkRange_sound 18739 1024 block_18 R (by omega) h18
  by_cases h19 : R < 20787
  · exact checkRange_sound 19763 1024 block_19 R (by omega) h19
  by_cases h20 : R < 21811
  · exact checkRange_sound 20787 1024 block_20 R (by omega) h20
  by_cases h21 : R < 22835
  · exact checkRange_sound 21811 1024 block_21 R (by omega) h21
  by_cases h22 : R < 23859
  · exact checkRange_sound 22835 1024 block_22 R (by omega) h22
  by_cases h23 : R < 24883
  · exact checkRange_sound 23859 1024 block_23 R (by omega) h23
  by_cases h24 : R < 25907
  · exact checkRange_sound 24883 1024 block_24 R (by omega) h24
  by_cases h25 : R < 26931
  · exact checkRange_sound 25907 1024 block_25 R (by omega) h25
  by_cases h26 : R < 27955
  · exact checkRange_sound 26931 1024 block_26 R (by omega) h26
  by_cases h27 : R < 28979
  · exact checkRange_sound 27955 1024 block_27 R (by omega) h27
  by_cases h28 : R < 30003
  · exact checkRange_sound 28979 1024 block_28 R (by omega) h28
  by_cases h29 : R < 31027
  · exact checkRange_sound 30003 1024 block_29 R (by omega) h29
  by_cases h30 : R < 32051
  · exact checkRange_sound 31027 1024 block_30 R (by omega) h30
  by_cases h31 : R < 33075
  · exact checkRange_sound 32051 1024 block_31 R (by omega) h31
  by_cases h32 : R < 34099
  · exact checkRange_sound 33075 1024 block_32 R (by omega) h32
  by_cases h33 : R < 35123
  · exact checkRange_sound 34099 1024 block_33 R (by omega) h33
  by_cases h34 : R < 36147
  · exact checkRange_sound 35123 1024 block_34 R (by omega) h34
  by_cases h35 : R < 37171
  · exact checkRange_sound 36147 1024 block_35 R (by omega) h35
  by_cases h36 : R < 38195
  · exact checkRange_sound 37171 1024 block_36 R (by omega) h36
  by_cases h37 : R < 39219
  · exact checkRange_sound 38195 1024 block_37 R (by omega) h37
  by_cases h38 : R < 40243
  · exact checkRange_sound 39219 1024 block_38 R (by omega) h38
  by_cases h39 : R < 41267
  · exact checkRange_sound 40243 1024 block_39 R (by omega) h39
  by_cases h40 : R < 42291
  · exact checkRange_sound 41267 1024 block_40 R (by omega) h40
  by_cases h41 : R < 43315
  · exact checkRange_sound 42291 1024 block_41 R (by omega) h41
  by_cases h42 : R < 44339
  · exact checkRange_sound 43315 1024 block_42 R (by omega) h42
  by_cases h43 : R < 45363
  · exact checkRange_sound 44339 1024 block_43 R (by omega) h43
  by_cases h44 : R < 46387
  · exact checkRange_sound 45363 1024 block_44 R (by omega) h44
  by_cases h45 : R < 47411
  · exact checkRange_sound 46387 1024 block_45 R (by omega) h45
  by_cases h46 : R < 48435
  · exact checkRange_sound 47411 1024 block_46 R (by omega) h46
  by_cases h47 : R < 49459
  · exact checkRange_sound 48435 1024 block_47 R (by omega) h47
  by_cases h48 : R < 50483
  · exact checkRange_sound 49459 1024 block_48 R (by omega) h48
  by_cases h49 : R < 51507
  · exact checkRange_sound 50483 1024 block_49 R (by omega) h49
  by_cases h50 : R < 52531
  · exact checkRange_sound 51507 1024 block_50 R (by omega) h50
  by_cases h51 : R < 53555
  · exact checkRange_sound 52531 1024 block_51 R (by omega) h51
  by_cases h52 : R < 54579
  · exact checkRange_sound 53555 1024 block_52 R (by omega) h52
  by_cases h53 : R < 55603
  · exact checkRange_sound 54579 1024 block_53 R (by omega) h53
  by_cases h54 : R < 56627
  · exact checkRange_sound 55603 1024 block_54 R (by omega) h54
  by_cases h55 : R < 57651
  · exact checkRange_sound 56627 1024 block_55 R (by omega) h55
  by_cases h56 : R < 58675
  · exact checkRange_sound 57651 1024 block_56 R (by omega) h56
  by_cases h57 : R < 59699
  · exact checkRange_sound 58675 1024 block_57 R (by omega) h57
  by_cases h58 : R < 60723
  · exact checkRange_sound 59699 1024 block_58 R (by omega) h58
  by_cases h59 : R < 61747
  · exact checkRange_sound 60723 1024 block_59 R (by omega) h59
  by_cases h60 : R < 62771
  · exact checkRange_sound 61747 1024 block_60 R (by omega) h60
  by_cases h61 : R < 63795
  · exact checkRange_sound 62771 1024 block_61 R (by omega) h61
  by_cases h62 : R < 64819
  · exact checkRange_sound 63795 1024 block_62 R (by omega) h62
  exact checkRange_sound 64819 718 block_63 R (by omega) (by omega)

end Collatz.FlatCycles.FiniteAmplitude
namespace Collatz.FlatCycles.OddCycle
variable {R : ℕ} [NeZero R]

/-- Unconditional amplitude exclusion through odd period 65536, on actual primitive cycles. -/
theorem amplitude_individual_periods (C : OddCycle R) (hR : R ≠ 1) (hsmall : R ≤ 65536) :
    (243/100 : ℝ) < C.amplitude := by
  by_cases h306 : R ≤ 306
  · exact C.amplitude_small_period hR h306
  · by_contra h
    exact FiniteAmplitude.excludes_one C hR (le_of_not_gt h)
      (FiniteAmplitude.all_individual_certificates (by omega) hsmall)

end Collatz.FlatCycles.OddCycle
