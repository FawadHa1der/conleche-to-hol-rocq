From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import Syntax LevelCompare.
Import ListNotations.
Module U := UniverseCompare.

Example substitution_preserves_other_parameters :
  U.subst [uParamName] [LZero] (LMax (LParam uParamName) (LParam vParamName)) =
  LMax LZero (LParam vParamName).
Proof. vm_compute; reflexivity. Qed.
Example max_commutative_comparison :
  U.isEquiv (LMax (LParam uParamName) (LParam vParamName))
    (LMax (LParam vParamName) (LParam uParamName)) = Some true.
Proof. vm_compute; reflexivity. Qed.
Example imax_nested_comparison :
  U.isEquiv (LIMax (LParam uParamName) (LIMax (LParam vParamName) (LParam natName)))
    (LMax (LIMax (LParam uParamName) (LParam natName))
      (LIMax (LParam vParamName) (LParam natName))) = Some true.
Proof. vm_compute; reflexivity. Qed.
Example imax_distributes_comparison :
  U.isEquiv (LIMax (LParam uParamName) (LMax (LParam vParamName) (LParam natName)))
    (LMax (LIMax (LParam uParamName) (LParam vParamName))
      (LIMax (LParam uParamName) (LParam natName))) = Some true.
Proof. vm_compute; reflexivity. Qed.
Example unequal_levels_are_negative :
  U.isEquiv (LParam uParamName) (LSucc (LParam uParamName)) = Some false.
Proof. vm_compute; reflexivity. Qed.
Example exhausted_comparison_is_not_negative :
  U.leqCore 0 (LParam uParamName) (LParam vParamName) 0%Z = None.
Proof. reflexivity. Qed.
Example zero_shortcut_needs_fuel : U.leqCore 0 LZero LZero 0%Z = None.
Proof. reflexivity. Qed.
Example zero_shortcut_before_case_dispatch :
  U.leqCore 1 LZero (LIMax (LParam uParamName) (LParam vParamName)) 0%Z = Some true.
Proof. reflexivity. Qed.
Example negative_difference : U.leqCore 1 LZero LZero (-1)%Z = Some false.
Proof. reflexivity. Qed.
Example zeroness_keeps_parameter_order_and_duplicates :
  U.zeronessOf (LMax (LParam uParamName) (LMax (LParam vParamName) (LParam uParamName))) =
    U.IfAllZero [uParamName; vParamName; uParamName].
Proof. reflexivity. Qed.
Example imax_zeroness_uses_right_side :
  U.zeronessOf (LIMax (LSucc LZero) (LParam uParamName)) = U.IfAllZero [uParamName].
Proof. reflexivity. Qed.
