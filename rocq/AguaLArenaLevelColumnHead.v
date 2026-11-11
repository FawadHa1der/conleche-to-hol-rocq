(** The original inline reader's four assignments, including the checked
    literal tag-table lookup, produce the exact logical reader inputs. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLArenaMemory AguaLArenaLevelColumnCode.
Import ListNotations X64Words X64CompilerBin AguaL AguaLArenaMemory AguaLArenaLevelColumnCode.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaLevelColumnHead.
Definition levelColumnState table s := setLoc (setLoc (setLoc (setLoc s 5 (W 0))
  6 (handleTagWord table (locals s 1))) 7 (handleTierWord (locals s 1))) 8 (handleIndexWord (locals s 1)).
Local Opaque U W evalBin.
Theorem level_column_head p k table tail s r final :
  step p k (levelColumnHead table tail) s=Ok (r,final) ->
  step p k tail (levelColumnState table s)=Ok (r,final).
Proof.
  unfold levelColumnHead; cbn [step evalE handleTagExpr handleTierExpr handleIndexExpr bind setLoc locals heap Nat.eqb].
  unfold ldc,checked,mapResult.
  change (evalBin BAnd (evalBin BShr (locals s 1) (W 26)) (W 31)) with (handleTagSelector (locals s 1)).
  destruct (getZ table (U (handleTagSelector (locals s 1)))) as [g|] eqn:Tag; cbn [bind]; [|discriminate].
  intro Run; unfold levelColumnState,handleTagWord,getD; rewrite Tag; exact Run.
Qed.
Theorem level_column_head_frame table s : heap (levelColumnState table s)=heap s /\
  (forall j,(j<5)%nat -> locals (levelColumnState table s) j=locals s j).
Proof.
  split; [reflexivity|].
  intros j J; destruct j as [|[|[|[|[|j]]]]]; try reflexivity.
  lia.
Qed.
Print Assumptions level_column_head.
End AguaLArenaLevelColumnHead.
