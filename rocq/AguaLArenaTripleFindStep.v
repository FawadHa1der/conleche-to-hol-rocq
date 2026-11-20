(** One actual let/projection probe iteration follows the fingerprint filter
    and full-width comparisons, preserving memory and all three query fields. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLArenaFindCode AguaLArenaFindLoad
  AguaLArenaFindKey AguaLArenaFindAdvance AguaLArenaFindStep AguaLArenaTripleExprLayout
  AguaLArenaTripleFindCode AguaLArenaTripleFindMatch.
Import ListNotations X64Words X64CompilerBin AguaL AguaLArenaFindCode AguaLArenaFindLoad
  AguaLArenaFindKey AguaLArenaFindAdvance AguaLArenaFindStep AguaLArenaTripleExprLayout
  AguaLArenaTripleFindCode AguaLArenaTripleFindMatch.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaTripleFindStep.
Definition tripleMatchAt kind s raw := (tripleMatch kind) (heap s) (locals s 0) (locals s 10) (locals s 11) (locals s 12)
  (sub (sub raw (locals s 6)) (W 1)).
Definition TripleStepPost kind s r t := exists raw,
  getZ (words (heap s) (tierA (tripleSlotArray kind) (locals s 0))) (U (loadAddress s))=Some raw /\
  ((U raw<=U (locals s 6) /\ r=Returned [W 0;W 0;locals s 3;locals s 4] /\ t=loadState s raw) \/
   (U (locals s 6)<U raw /\ exists key,
    getZ (words (heap s) (tierA (tripleSlotArray kind) (locals s 0))) (U (add (loadAddress s) (W 1)))=Some key /\
    ((key=locals s 7 /\ (tripleMatchAt kind) s raw=true /\
      r=Returned [W 1;sub (sub raw (locals s 6)) (W 1);locals s 3;locals s 4] /\ t=decodedState s raw) \/
     ((key<>locals s 7 \/ (tripleMatchAt kind) s raw=false) /\ r=Normal /\ t=advanceState (decodedState s raw))))).
Local Opaque U W tripleMatch.
Theorem triple_step_success kind p k s r t : step p k (tripleFindStep kind) s=Ok (r,t) -> (TripleStepPost kind) s r t.
Proof.
  intro Run; unfold tripleFindStep in Run; cbn [step] in Run.
  destruct (step p k (findLoad (tripleSlotArray kind)) s) as [[sig mid]|err] eqn:Load; cbn [bind] in Run; [|discriminate].
  destruct (find_load_success p k (tripleSlotArray kind) s sig mid Load) as [raw [Read [Free|Live]]].
  - destruct Free as [Base [Signal State]]; subst sig mid; cbn [bind] in Run; inversion Run; subst r t.
    exists raw; split; [exact Read|left; auto].
  - destruct Live as [Base [Signal State]]; subst sig mid; fold (decodedState s raw) in Run.
    destruct (evalC (findKey (tripleSlotArray kind)) (decodedState s raw)) as [test|err] eqn:Test;
      cbn [bind] in Run; [|discriminate].
    destruct (find_key_success (tripleSlotArray kind) (decodedState s raw) test Test) as [key [Key TestValue]].
    change (getZ (words (heap s) (tierA (tripleSlotArray kind) (locals s 0))) (U (add (loadAddress s) (W 1)))=Some key) in Key.
    change (test=eqb key (locals s 7)) in TestValue.
    destruct test; cbn [bind step] in Run.
    + destruct (evalC (tripleFindMatch kind) (decodedState s raw)) as [matched|err] eqn:Match;
        cbn [bind] in Run; [|discriminate].
      pose proof (triple_find_match kind (decodedState s raw) matched Match) as Matched.
      cbn[decodedState loadState setLoc locals heap Nat.eqb]in Matched;fold(tripleMatchAt kind s raw)in Matched.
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
Print Assumptions triple_step_success.
End AguaLArenaTripleFindStep.
