(** Successful execution of the real checked slot load and generation-base
    test.  An out-of-range load cannot satisfy this success theorem. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLArenaFindCode.
Import ListNotations X64Words X64CompilerBin AguaL AguaLArenaFindCode.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaFindLoad.
Definition loadAddress s := add (locals s 8) (mul (locals s 3) (W 2)).
Definition loadState s raw := setLoc (setLoc s 9 (loadAddress s)) 5 raw.
Theorem find_load_success p k sa s r t : step p k (findLoad sa) s=Ok (r,t) ->
  exists raw,getZ (words (heap s) (tierA sa (locals s 0))) (U (loadAddress s))=Some raw /\
  ((U raw<=U (locals s 6) /\ r=Returned [W 0;W 0;locals s 3;locals s 4] /\ t=loadState s raw) \/
   (U (locals s 6)<U raw /\ r=Normal /\ t=setLoc (loadState s raw) 5 (sub raw (locals s 6)))).
Proof.
  unfold findLoad; cbn [step evalE evalC evalArgs bind setLoc heap locals Nat.eqb evalCmp evalBin].
  unfold ld64,checked; cbn [Nat.eqb].
  fold add mul sub; unfold loadAddress.
  destruct (getZ (words (heap s) (tierA sa (locals s 0))) (U (add (locals s 8) (mul (locals s 3) (W 2))))) as [raw|] eqn:Read;
    cbn [bind setLoc heap locals Nat.eqb]; [|discriminate].
  destruct (U raw<=?U (locals s 6)) eqn:Base; cbn [bind step evalE evalArgs setLoc locals heap Nat.eqb] ; intro Run;
    inversion Run; subst r t; exists raw; split; [reflexivity| |reflexivity|].
  - left; split; [apply Z.leb_le; exact Base|split; reflexivity].
  - right; split; [apply Z.leb_gt; exact Base|split; reflexivity].
Qed.
Print Assumptions find_load_success.
End AguaLArenaFindLoad.
