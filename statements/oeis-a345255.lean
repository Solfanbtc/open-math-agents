import Mathlib

/-!
# A345255: Carter and Reyes sequence for the game of countably infinitely many hats.

Source: https://oeis.org/A345255 (Frédéric Ruget; OEIS Foundation, CC BY-SA 4.0). See also
S. Wagon, "An Infinitely Puzzling Hat Problem" (linked from the entry).
Credit: @Solfanbtc

The game (OEIS): two players each have countably infinitely many hats put on their heads. Each
hat is either black or white with equal probability; the players are only able to see the hats
on the other player's head; simultaneously both players guess and point to a hat on their own
head; they win if both pick out a white hat. The Carter and Reyes strategy (and the Tiefenbruck
strategy, A345257) achieves a probability of success of 7/20, and "it is an open problem whether
strategies can achieve results better than 7/20".

Conjecture (OEIS): the Carter and Reyes strategy is one of several optimal strategies. Since it
wins with probability 7/20, this says that no strategy wins with probability larger than 7/20.

Formalization notes.
* Hat configurations are x, y : ℕ → Bool (true = white), all hats independent and uniform: the
  infinite product of the uniform measure on Bool (`Measure.infinitePi`), one copy for each
  player.
* A strategy for a player is a measurable map from the configuration it sees (the other
  player's hats) to the index of a hat on its own head. Player 1 (hats x) points to f(y) and
  player 2 (hats y) points to g(x); they win iff x(f(y)) and y(g(x)) are both white.
  Measurability is needed for the winning probability to be defined; randomized strategies
  are mixtures of deterministic ones and cannot do better, so deterministic strategies suffice.
* The statement is the optimality bound: every pair of strategies wins with probability at
  most 7/20.
-/

namespace OMA.S_oeis_a345255

open MeasureTheory

/-- The distribution of one player's hats: independent fair coins. -/
noncomputable def hats : Measure (ℕ → Bool) :=
  Measure.infinitePi fun _ : ℕ => (PMF.uniformOfFintype Bool).toMeasure

/-- The winning event for the strategies f (player 1, sees y) and g (player 2, sees x). -/
def win (f g : (ℕ → Bool) → ℕ) : Set ((ℕ → Bool) × (ℕ → Bool)) :=
  {p | p.1 (f p.2) = true ∧ p.2 (g p.1) = true}

theorem main : ∀ f g : (ℕ → Bool) → ℕ, Measurable f → Measurable g →
    (hats.prod hats) (win f g) ≤ 7 / 20 := by
  sorry

end OMA.S_oeis_a345255
