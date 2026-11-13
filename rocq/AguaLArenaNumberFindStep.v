(** One actual numeric-name probe iteration follows the fingerprint filter
    and full-width comparisons, preserving memory and both query fields. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLArenaFindCode AguaLArenaFindLoad
  AguaLArenaFindKey AguaLArenaFindAdvance AguaLArenaFindStep AguaLArenaNameNumberRelation
  AguaLArenaNumberFindCode AguaLArenaNumberFindMatch.
Import ListNotations X64Words X64CompilerBin AguaL AguaLArenaFindCode AguaLArenaFindLoad
  AguaLArenaFindKey AguaLArenaFindAdvance AguaLArenaFindStep AguaLArenaNameNumberRelation
  AguaLArenaNumberFindCode AguaLArenaNumberFindMatch.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaNumberFindStep.
Definition numberMatchAt s raw := nameNumberMatch (heap s) (locals s 0) (locals s 10) (locals s 11)
  (sub (sub raw (locals s 6)) (W 1)).
Definition NumberStepPost s r t := exists raw,
  getZ (words (heap s) (tierA 38 (locals s 0))) (U (loadAddress s))=Some raw /\
  ((U raw<=U (locals s 6) /\ r=Returned [W 0;W 0;locals s 3;locals s 4] /\ t=loadState s raw) \/
   (U (locals s 6)<U raw /\ exists key,
    getZ (words (heap s) (tierA 38 (locals s 0))) (U (add (loadAddress s) (W 1)))=Some key /\
    ((key=locals s 7 /\ numberMatchAt s raw=true /\
      r=Returned [W 1;sub (sub raw (locals s 6)) (W 1);locals s 3;locals s 4] /\ t=decodedState s raw) \/
     ((key<>locals s 7 \/ numberMatchAt s raw=false) /\ r=Normal /\ t=advanceState (decodedState s raw))))).
Theorem number_step_success p k s r t : step p k numberFindStep s=Ok (r,t) -> NumberStepPost s r t.
Proof.
  intro Run; unfold numberFindStep in Run; cbn [step] in Run.
  destruct (step p k (findLoad 38) s) as [[sig mid]|err] eqn:Load; cbn [bind] in Run; [|discriminate].
  destruct (find_load_success p k 38 s sig mid Load) as [raw [Read [Free|Live]]].
  - destruct Free as [Base [Signal State]]; subst sig mid; cbn [bind] in Run; inversion Run; subst r t.
    exists raw; split; [exact Read|left; auto].
  - destruct Live as [Base [Signal State]]; subst sig mid; fold (decodedState s raw) in Run.
    destruct (evalC (findKey 38) (decodedState s raw)) as [test|err] eqn:Test;
      cbn [bind] in Run; [|discriminate].
    destruct (find_key_success 38 (decodedState s raw) test Test) as [key [Key TestValue]].
    change (getZ (words (heap s) (tierA 38 (locals s 0))) (U (add (loadAddress s) (W 1)))=Some key) in Key.
    change (test=eqb key (locals s 7)) in TestValue.
    destruct test; cbn [bind step] in Run.
    + destruct (evalC numberFindMatch (decodedState s raw)) as [matched|err] eqn:Match;
        cbn [bind] in Run; [|discriminate].
      pose proof (number_find_match (decodedState s raw) matched Match) as Matched.
      change (matched=numberMatchAt s raw) in Matched.
      destruct matched; cbn [bind] in Run.
      * rewrite find_hit in Run; cbn [bind] in Run; inversion Run; subst r t.
        exists raw; split; [exact Read|right; split; [exact Base|exists key; split; [exact Key|left]]].
        split; [apply eqb_spec; symmetry; exact TestValue|split; [symmetry; exact Matched|split; reflexivity]].
      * rewrite find_advance in Run; inversion Run; subst r t.
        exists raw; split; [exact Read|right; split; [exact Base|exists key; split; [exact Key|right]]].
        split; [right; symmetry; exact Matched|split; reflexivity].
    + rewrite find_advance in Run; inversion Run; subst r t.
      exists raw; split; [exact Read|right; split; [exact Base|exists key; split; [exact Key|right]]].
      split; [left; apply eqb_false; symmetry; exact TestValue|split; reflexivity].
Qed.
Print Assumptions number_step_success.
End AguaLArenaNumberFindStep.
