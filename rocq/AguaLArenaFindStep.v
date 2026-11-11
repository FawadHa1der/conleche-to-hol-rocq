(** Exact successful execution of one complete source cons-find iteration:
    checked loads, generation rejection, key comparison and cursor advance. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLArenaFindCode AguaLArenaFindLoad
  AguaLArenaFindKey AguaLArenaFindAdvance.
Import ListNotations X64Words X64CompilerBin AguaL AguaLArenaFindCode AguaLArenaFindLoad
  AguaLArenaFindKey AguaLArenaFindAdvance.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaFindStep.
Definition decodedState s raw := setLoc (loadState s raw) 5 (sub raw (locals s 6)).
Definition ExactStepPost sa s r t := exists raw,
  getZ (words (heap s) (tierA sa (locals s 0))) (U (loadAddress s))=Some raw /\
  ((U raw<=U (locals s 6) /\ r=Returned [W 0;W 0;locals s 3;locals s 4] /\ t=loadState s raw) \/
   (U (locals s 6)<U raw /\ exists key,
    getZ (words (heap s) (tierA sa (locals s 0))) (U (add (loadAddress s) (W 1)))=Some key /\
    ((key=locals s 7 /\ r=Returned [W 1;sub (sub raw (locals s 6)) (W 1);locals s 3;locals s 4] /\
      t=decodedState s raw) \/
     (key<>locals s 7 /\ r=Normal /\ t=advanceState (decodedState s raw))))).
Theorem exact_step_success p k sa s r t : step p k (exactFindStep sa) s=Ok (r,t) -> ExactStepPost sa s r t.
Proof.
  intro Run; unfold exactFindStep in Run; cbn [step] in Run.
  destruct (step p k (findLoad sa) s) as [[sig mid]|err] eqn:Load; cbn [bind] in Run; [|discriminate].
  destruct (find_load_success p k sa s sig mid Load) as [raw [Read [Free|Live]]].
  - destruct Free as [Base [Signal State]]; subst sig mid; cbn [bind] in Run; inversion Run; subst r t.
    exists raw; split; [exact Read|left; auto].
  - destruct Live as [Base [Signal State]]; subst sig mid; fold (decodedState s raw) in Run.
    destruct (evalC (findKey sa) (decodedState s raw)) as [test|err] eqn:Test;
      cbn [bind] in Run; [|discriminate].
    destruct (find_key_success sa (decodedState s raw) test Test) as [key [Key TestValue]].
    change (getZ (words (heap s) (tierA sa (locals s 0))) (U (add (loadAddress s) (W 1)))=Some key) in Key.
    change (test=eqb key (locals s 7)) in TestValue.
    destruct test; cbn [bind step] in Run.
    + rewrite find_hit in Run; cbn [bind] in Run; inversion Run; subst r t.
      exists raw; split; [exact Read|right; split; [exact Base|exists key; split; [exact Key|left]]].
      split; [apply eqb_spec; symmetry; exact TestValue|split; reflexivity].
    + rewrite find_advance in Run; inversion Run; subst r t.
      exists raw; split; [exact Read|right; split; [exact Base|exists key; split; [exact Key|right]]].
      split; [apply eqb_false; symmetry; exact TestValue|split; reflexivity].
Qed.
Print Assumptions exact_step_success.
End AguaLArenaFindStep.
