import Ooc.Sqs
/- A cyclic Steiner quadruple system of order 28, equal to its mirror image, and the optimal (28, 4, 2) code it gives.
The patterns are those of codes/ooc_28.txt, each one written from a convenient first pulse. -/
namespace Ooc

def S28 : List (List Nat) :=
  [[0, 1, 14, 27], [0, 1, 3, 26], [0, 1, 4, 20], [0, 8, 24, 27], [0, 1, 5, 24], [0, 1, 6, 21],
   [0, 7, 22, 27], [0, 1, 7, 12], [0, 16, 21, 27], [0, 1, 10, 11], [0, 1, 13, 16], [0, 2, 14, 26],
   [0, 2, 6, 24], [0, 2, 7, 19], [0, 9, 21, 26], [0, 2, 8, 10], [0, 2, 9, 13], [0, 15, 19, 26],
   [0, 2, 12, 18], [0, 3, 14, 25], [0, 3, 7, 18], [0, 10, 21, 25], [0, 3, 8, 21], [0, 7, 20, 25],
   [0, 3, 9, 22], [0, 3, 11, 20], [0, 4, 14, 24], [0, 5, 14, 23], [0, 6, 14, 22]]

theorem check28 : checkSQS 28 S28 true = true := by decide +kernel

theorem sqs28 : IsSQS 28 (system 28 S28 true) := isSQS_of_check check28

theorem optimal28 : (∃ C, IsCode 28 C ∧ C.length = 29) ∧ ∀ C, IsCode 28 C → C.length ≤ 29 :=
  ⟨⟨S28, isCode_of_checkSQS check28, by decide +kernel⟩, fun C h => by have := h.bound; omega⟩

end Ooc
