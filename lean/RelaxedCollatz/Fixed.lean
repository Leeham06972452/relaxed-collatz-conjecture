import RelaxedCollatz.Assemble
import RelaxedCollatz.Shorts0
import RelaxedCollatz.Shorts1
import RelaxedCollatz.Shorts2

namespace RelaxedCollatz.Certificate
set_option maxHeartbeats 6000000
set_option maxRecDepth 16000

theorem fromFixed (u a b l h : ℕ) (p : Short (root u) a b l h)
    (e : baseB a = b ∧ (slice (box u) a b).l = l ∧ (slice (box u) a b).r = h) :
    ShortAt u a := by
  unfold ShortAt
  dsimp only
  rw [e.1, e.2.1, e.2.2]
  exact p

theorem fixed2 (u : ℕ) (hu : u < 8) : ShortAt u 2 := by
  have h : u = 0 ∨ u = 1 ∨ u = 2 ∨ u = 3 ∨ u = 4 ∨ u = 5 ∨ u = 6 ∨ u = 7 := by omega
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact @fromFixed 0 2 3 7 14 (@Shorts0.goal16) (by decide +kernel)
  · exact @fromFixed 1 2 3 9 13 (@Shorts0.goal17) (by decide +kernel)
  · exact @fromFixed 2 2 3 10 15 (@Shorts0.goal18) (by decide +kernel)
  · exact @fromFixed 3 2 3 9 11 (@Shorts0.goal19) (by decide +kernel)
  · exact @fromFixed 4 2 3 9 13 (@Shorts0.goal20) (by decide +kernel)
  · exact @fromFixed 5 2 3 5 12 (@Shorts0.goal21) (by decide +kernel)
  · exact @fromFixed 6 2 3 9 10 (@Shorts0.goal22) (by decide +kernel)
  · exact @fromFixed 7 2 3 9 9 (@Shorts0.goal23) (by decide +kernel)

theorem fixed3 (u : ℕ) (hu : u < 8) : ShortAt u 3 := by
  have h : u = 0 ∨ u = 1 ∨ u = 2 ∨ u = 3 ∨ u = 4 ∨ u = 5 ∨ u = 6 ∨ u = 7 := by omega
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact @fromFixed 0 3 5 19 44 (@Shorts0.goal24) (by decide +kernel)
  · exact @fromFixed 1 3 5 27 41 (@Shorts0.goal25) (by decide +kernel)
  · exact @fromFixed 2 3 5 30 45 (@Shorts0.goal26) (by decide +kernel)
  · exact @fromFixed 3 3 5 27 34 (@Shorts0.goal27) (by decide +kernel)
  · exact @fromFixed 4 3 5 25 39 (@Shorts0.goal28) (by decide +kernel)
  · exact @fromFixed 5 3 5 15 38 (@Shorts0.goal29) (by decide +kernel)
  · exact @fromFixed 6 3 5 27 32 (@Shorts0.goal30) (by decide +kernel)
  · exact @fromFixed 7 3 5 25 27 (@Shorts0.goal31) (by decide +kernel)

theorem fixed4 (u : ℕ) (hu : u < 8) : ShortAt u 4 := by
  have h : u = 0 ∨ u = 1 ∨ u = 2 ∨ u = 3 ∨ u = 4 ∨ u = 5 ∨ u = 6 ∨ u = 7 := by omega
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact @fromFixed 0 4 6 55 132 (@Shorts0.goal32) (by decide +kernel)
  · exact @fromFixed 1 4 6 81 123 (@Shorts0.goal33) (by decide +kernel)
  · exact @fromFixed 2 4 6 90 137 (@Shorts0.goal34) (by decide +kernel)
  · exact @fromFixed 3 4 6 81 104 (@Shorts0.goal35) (by decide +kernel)
  · exact @fromFixed 4 4 6 73 118 (@Shorts0.goal36) (by decide +kernel)
  · exact @fromFixed 5 4 6 45 114 (@Shorts0.goal37) (by decide +kernel)
  · exact @fromFixed 6 4 6 81 97 (@Shorts0.goal38) (by decide +kernel)
  · exact @fromFixed 7 4 6 73 83 (@Shorts0.goal39) (by decide +kernel)

theorem fixed5 (u : ℕ) (hu : u < 8) : ShortAt u 5 := by
  have h : u = 0 ∨ u = 1 ∨ u = 2 ∨ u = 3 ∨ u = 4 ∨ u = 5 ∨ u = 6 ∨ u = 7 := by omega
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact @fromFixed 0 5 8 163 396 (@Shorts0.goal40) (by decide +kernel)
  · exact @fromFixed 1 5 8 243 371 (@Shorts0.goal41) (by decide +kernel)
  · exact @fromFixed 2 5 8 270 413 (@Shorts0.goal42) (by decide +kernel)
  · exact @fromFixed 3 5 8 243 313 (@Shorts0.goal43) (by decide +kernel)
  · exact @fromFixed 4 5 8 217 354 (@Shorts0.goal44) (by decide +kernel)
  · exact @fromFixed 5 5 8 135 342 (@Shorts0.goal45) (by decide +kernel)
  · exact @fromFixed 6 5 8 243 291 (@Shorts0.goal46) (by decide +kernel)
  · exact @fromFixed 7 5 8 218 251 (@Shorts0.goal47) (by decide +kernel)

theorem fixed6 (u : ℕ) (hu : u < 8) : ShortAt u 6 := by
  have h : u = 0 ∨ u = 1 ∨ u = 2 ∨ u = 3 ∨ u = 4 ∨ u = 5 ∨ u = 6 ∨ u = 7 := by omega
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact @fromFixed 0 6 9 489 1188 (@Shorts0.goal48) (by decide +kernel)
  · exact @fromFixed 1 6 9 729 1115 (@Shorts0.goal49) (by decide +kernel)
  · exact @fromFixed 2 6 9 810 1239 (@Shorts0.goal50) (by decide +kernel)
  · exact @fromFixed 3 6 9 729 940 (@Shorts0.goal51) (by decide +kernel)
  · exact @fromFixed 4 6 9 649 1064 (@Shorts0.goal52) (by decide +kernel)
  · exact @fromFixed 5 6 9 405 1027 (@Shorts0.goal53) (by decide +kernel)
  · exact @fromFixed 6 6 9 729 874 (@Shorts0.goal54) (by decide +kernel)
  · exact @fromFixed 7 6 9 653 754 (@Shorts0.goal55) (by decide +kernel)

theorem fixed7 (u : ℕ) (hu : u < 8) : ShortAt u 7 := by
  have h : u = 0 ∨ u = 1 ∨ u = 2 ∨ u = 3 ∨ u = 4 ∨ u = 5 ∨ u = 6 ∨ u = 7 := by omega
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact @fromFixed 0 7 11 1466 3564 (@Shorts0.goal56) (by decide +kernel)
  · exact @fromFixed 1 7 11 2187 3346 (@Shorts0.goal57) (by decide +kernel)
  · exact @fromFixed 2 7 11 2428 3717 (@Shorts0.goal58) (by decide +kernel)
  · exact @fromFixed 3 7 11 2187 2821 (@Shorts0.goal59) (by decide +kernel)
  · exact @fromFixed 4 7 11 1947 3193 (@Shorts0.goal60) (by decide +kernel)
  · exact @fromFixed 5 7 11 1214 3083 (@Shorts0.goal61) (by decide +kernel)
  · exact @fromFixed 6 7 11 2187 2624 (@Shorts0.goal62) (by decide +kernel)
  · exact @fromFixed 7 7 11 1958 2263 (@Shorts0.goal63) (by decide +kernel)

theorem fixed8 (u : ℕ) (hu : u < 8) : ShortAt u 8 := by
  have h : u = 0 ∨ u = 1 ∨ u = 2 ∨ u = 3 ∨ u = 4 ∨ u = 5 ∨ u = 6 ∨ u = 7 := by omega
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact @fromFixed 0 8 13 4396 10694 (@Shorts0.goal64) (by decide +kernel)
  · exact @fromFixed 1 8 13 6561 10038 (@Shorts0.goal65) (by decide +kernel)
  · exact @fromFixed 2 8 13 7283 11153 (@Shorts0.goal66) (by decide +kernel)
  · exact @fromFixed 3 8 13 6561 8463 (@Shorts0.goal67) (by decide +kernel)
  · exact @fromFixed 4 8 13 5840 9579 (@Shorts0.goal68) (by decide +kernel)
  · exact @fromFixed 5 8 13 3642 9251 (@Shorts0.goal69) (by decide +kernel)
  · exact @fromFixed 6 8 13 6561 7873 (@Shorts0.goal70) (by decide +kernel)
  · exact @fromFixed 7 8 13 5873 6790 (@Shorts0.goal71) (by decide +kernel)

theorem fixed9 (u : ℕ) (hu : u < 8) : ShortAt u 9 := by
  have h : u = 0 ∨ u = 1 ∨ u = 2 ∨ u = 3 ∨ u = 4 ∨ u = 5 ∨ u = 6 ∨ u = 7 := by omega
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact @fromFixed 0 9 14 13188 32083 (@Shorts0.goal72) (by decide +kernel)
  · exact @fromFixed 1 9 14 19683 30114 (@Shorts0.goal73) (by decide +kernel)
  · exact @fromFixed 2 9 14 21849 33461 (@Shorts0.goal74) (by decide +kernel)
  · exact @fromFixed 3 9 14 19683 25391 (@Shorts0.goal75) (by decide +kernel)
  · exact @fromFixed 4 9 14 17518 28737 (@Shorts0.goal76) (by decide +kernel)
  · exact @fromFixed 5 9 14 10925 27753 (@Shorts0.goal77) (by decide +kernel)
  · exact @fromFixed 6 9 14 19683 23619 (@Shorts0.goal78) (by decide +kernel)
  · exact @fromFixed 7 9 14 17617 20371 (@Shorts0.goal79) (by decide +kernel)

theorem fixed10 (u : ℕ) (hu : u < 8) : ShortAt u 10 := by
  have h : u = 0 ∨ u = 1 ∨ u = 2 ∨ u = 3 ∨ u = 4 ∨ u = 5 ∨ u = 6 ∨ u = 7 := by omega
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact @fromFixed 0 10 16 39563 96249 (@Shorts0.goal80) (by decide +kernel)
  · exact @fromFixed 1 10 16 59049 90344 (@Shorts0.goal81) (by decide +kernel)
  · exact @fromFixed 2 10 16 65545 100383 (@Shorts0.goal82) (by decide +kernel)
  · exact @fromFixed 3 10 16 59049 76173 (@Shorts0.goal83) (by decide +kernel)
  · exact @fromFixed 4 10 16 52554 86211 (@Shorts0.goal84) (by decide +kernel)
  · exact @fromFixed 5 10 16 32773 83259 (@Shorts0.goal85) (by decide +kernel)
  · exact @fromFixed 6 10 16 59049 70858 (@Shorts0.goal86) (by decide +kernel)
  · exact @fromFixed 7 10 16 52849 61115 (@Shorts0.goal87) (by decide +kernel)

theorem fixed11 (u : ℕ) (hu : u < 8) : ShortAt u 11 := by
  have h : u = 0 ∨ u = 1 ∨ u = 2 ∨ u = 3 ∨ u = 4 ∨ u = 5 ∨ u = 6 ∨ u = 7 := by omega
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact @fromFixed 0 11 17 118689 288749 (@Shorts0.goal88) (by decide +kernel)
  · exact @fromFixed 1 11 17 177147 271034 (@Shorts0.goal89) (by decide +kernel)
  · exact @fromFixed 2 11 17 196634 301149 (@Shorts0.goal90) (by decide +kernel)
  · exact @fromFixed 3 11 17 177147 228519 (@Shorts0.goal91) (by decide +kernel)
  · exact @fromFixed 4 11 17 157661 258634 (@Shorts0.goal92) (by decide +kernel)
  · exact @fromFixed 5 11 17 98317 249777 (@Shorts0.goal93) (by decide +kernel)
  · exact @fromFixed 6 11 17 177147 212576 (@Shorts0.goal94) (by decide +kernel)
  · exact @fromFixed 7 11 17 158547 183347 (@Shorts0.goal95) (by decide +kernel)

theorem fixed12 (u : ℕ) (hu : u < 8) : ShortAt u 12 := by
  have h : u = 0 ∨ u = 1 ∨ u = 2 ∨ u = 3 ∨ u = 4 ∨ u = 5 ∨ u = 6 ∨ u = 7 := by omega
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact @fromFixed 0 12 19 356066 866248 (@Shorts1.goal96) (by decide +kernel)
  · exact @fromFixed 1 12 19 531441 813104 (@Shorts1.goal97) (by decide +kernel)
  · exact @fromFixed 2 12 19 589900 903449 (@Shorts1.goal98) (by decide +kernel)
  · exact @fromFixed 3 12 19 531441 685558 (@Shorts1.goal99) (by decide +kernel)
  · exact @fromFixed 4 12 19 472983 775903 (@Shorts1.goal100) (by decide +kernel)
  · exact @fromFixed 5 12 19 294950 749331 (@Shorts1.goal101) (by decide +kernel)
  · exact @fromFixed 6 12 19 531441 637729 (@Shorts1.goal102) (by decide +kernel)
  · exact @fromFixed 7 12 19 475640 550041 (@Shorts1.goal103) (by decide +kernel)

theorem fixed13 (u : ℕ) (hu : u < 8) : ShortAt u 13 := by
  have h : u = 0 ∨ u = 1 ∨ u = 2 ∨ u = 3 ∨ u = 4 ∨ u = 5 ∨ u = 6 ∨ u = 7 := by omega
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact @fromFixed 0 13 21 1068197 2598746 (@Shorts1.goal104) (by decide +kernel)
  · exact @fromFixed 1 13 21 1594323 2439314 (@Shorts1.goal105) (by decide +kernel)
  · exact @fromFixed 2 13 21 1769699 2710349 (@Shorts1.goal106) (by decide +kernel)
  · exact @fromFixed 3 13 21 1594323 2056676 (@Shorts1.goal107) (by decide +kernel)
  · exact @fromFixed 4 13 21 1418948 2327711 (@Shorts1.goal108) (by decide +kernel)
  · exact @fromFixed 5 13 21 884850 2247995 (@Shorts1.goal109) (by decide +kernel)
  · exact @fromFixed 6 13 21 1594323 1913187 (@Shorts1.goal110) (by decide +kernel)
  · exact @fromFixed 7 13 21 1426920 1650124 (@Shorts1.goal111) (by decide +kernel)

theorem fixed14 (u : ℕ) (hu : u < 8) : ShortAt u 14 := by
  have h : u = 0 ∨ u = 1 ∨ u = 2 ∨ u = 3 ∨ u = 4 ∨ u = 5 ∨ u = 6 ∨ u = 7 := by omega
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact @fromFixed 0 14 22 3204590 7796239 (@Shorts1.goal112) (by decide +kernel)
  · exact @fromFixed 1 14 22 4782969 7317942 (@Shorts1.goal113) (by decide +kernel)
  · exact @fromFixed 2 14 22 5309096 8131047 (@Shorts1.goal114) (by decide +kernel)
  · exact @fromFixed 3 14 22 4782969 6170030 (@Shorts1.goal115) (by decide +kernel)
  · exact @fromFixed 4 14 22 4256843 6983134 (@Shorts1.goal116) (by decide +kernel)
  · exact @fromFixed 5 14 22 2654548 6743986 (@Shorts1.goal117) (by decide +kernel)
  · exact @fromFixed 6 14 22 4782969 5739562 (@Shorts1.goal118) (by decide +kernel)
  · exact @fromFixed 7 14 22 4280758 4950372 (@Shorts1.goal119) (by decide +kernel)

theorem fixed15 (u : ℕ) (hu : u < 8) : ShortAt u 15 := by
  have h : u = 0 ∨ u = 1 ∨ u = 2 ∨ u = 3 ∨ u = 4 ∨ u = 5 ∨ u = 6 ∨ u = 7 := by omega
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact @fromFixed 0 15 24 9613768 23388718 (@Shorts2.goal120) (by decide +kernel)
  · exact @fromFixed 1 15 24 14348907 21953827 (@Shorts2.goal121) (by decide +kernel)
  · exact @fromFixed 2 15 24 15927287 24393141 (@Shorts2.goal122) (by decide +kernel)
  · exact @fromFixed 3 15 24 14348907 18510090 (@Shorts2.goal123) (by decide +kernel)
  · exact @fromFixed 4 15 24 12770528 20949404 (@Shorts2.goal124) (by decide +kernel)
  · exact @fromFixed 5 15 24 7963644 20231958 (@Shorts2.goal125) (by decide +kernel)
  · exact @fromFixed 6 15 24 14348907 17218688 (@Shorts2.goal126) (by decide +kernel)
  · exact @fromFixed 7 15 24 12842272 14851118 (@Shorts2.goal127) (by decide +kernel)

theorem fixed16 (u : ℕ) (hu : u < 8) : ShortAt u 16 := by
  have h : u = 0 ∨ u = 1 ∨ u = 2 ∨ u = 3 ∨ u = 4 ∨ u = 5 ∨ u = 6 ∨ u = 7 := by omega
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact @fromFixed 0 16 25 28841304 70166155 (@Shorts2.goal128) (by decide +kernel)
  · exact @fromFixed 1 16 25 43046721 65861483 (@Shorts2.goal129) (by decide +kernel)
  · exact @fromFixed 2 16 25 47781861 73179425 (@Shorts2.goal130) (by decide +kernel)
  · exact @fromFixed 3 16 25 43046721 55530270 (@Shorts2.goal131) (by decide +kernel)
  · exact @fromFixed 4 16 25 38311582 62848212 (@Shorts2.goal132) (by decide +kernel)
  · exact @fromFixed 5 16 25 23890931 60695876 (@Shorts2.goal133) (by decide +kernel)
  · exact @fromFixed 6 16 25 43046721 51656065 (@Shorts2.goal134) (by decide +kernel)
  · exact @fromFixed 7 16 25 38526816 44553356 (@Shorts2.goal135) (by decide +kernel)

theorem fixed (a : ℕ) (ha : 2 ≤ a) (hb : a ≤ 16) : ∀ u, u < 8 → ShortAt u a := by
  have h : a = 2 ∨ a = 3 ∨ a = 4 ∨ a = 5 ∨ a = 6 ∨ a = 7 ∨ a = 8 ∨ a = 9 ∨ a = 10 ∨ a = 11 ∨ a = 12 ∨ a = 13 ∨ a = 14 ∨ a = 15 ∨ a = 16 := by omega
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact fixed2
  · exact fixed3
  · exact fixed4
  · exact fixed5
  · exact fixed6
  · exact fixed7
  · exact fixed8
  · exact fixed9
  · exact fixed10
  · exact fixed11
  · exact fixed12
  · exact fixed13
  · exact fixed14
  · exact fixed15
  · exact fixed16

end RelaxedCollatz.Certificate
