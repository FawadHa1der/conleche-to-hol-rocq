(** One actual literal probe iteration executes the fingerprint filter
    and concrete matcher call. The extra match result local may be clobbered. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLArenaFindCode AguaLArenaFindLoad
  AguaLArenaFindKey AguaLArenaFindAdvance AguaLArenaFindStep AguaLArenaPackedInternControl
  AguaLArenaStringReadCode AguaLArenaLiteralReadCode AguaLArenaLiteralFindCode AguaLArenaLiteralKindFindCall.
Import ListNotations X64Words X64CompilerBin AguaL AguaLArenaFindCode AguaLArenaFindLoad
  AguaLArenaFindKey AguaLArenaFindAdvance AguaLArenaFindStep AguaLArenaPackedInternControl
  AguaLArenaStringReadCode AguaLArenaLiteralReadCode AguaLArenaLiteralFindCode AguaLArenaLiteralKindFindCall.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaLiteralKindFindStep.
Definition LiteralKindStepPost kind s r t := exists raw,
  getZ (words (heap s) (tierA 3 (locals s 0))) (U (loadAddress s))=Some raw /\
  ((U raw<=U (locals s 6) /\ r=Returned [W 0;W 0;locals s 3;locals s 4] /\ t=loadState s raw) \/
   (U (locals s 6)<U raw /\ exists key,
    getZ (words (heap s) (tierA 3 (locals s 0))) (U (add (loadAddress s) (W 1)))=Some key /\
    ((key=locals s 7 /\ literalKindMatchAt kind (decodedState s raw)=true /\
      r=Returned [W 1;sub (sub raw (locals s 6)) (W 1);locals s 3;locals s 4] /\ t=literalKindMatchedState kind (decodedState s raw)) \/
     ((key<>locals s 7 \/ literalKindMatchAt kind (decodedState s raw)=false) /\ r=Normal /\
       (t=advanceState (decodedState s raw) \/ t=advanceState (literalKindMatchedState kind (decodedState s raw))))))).
Local Opaque U W.
Theorem literal_kind_step_success kind p name eqName fuel s r t : lookup p eqName=Some exactLimbsEq ->
  lookup p name=Some (exactLiteralMatch kind eqName) ->
  step p (exec p fuel) (literalFindStep name) s=Ok (r,t) -> LiteralKindStepPost kind s r t.
Proof.
  intros Eq Lookup Run; unfold literalFindStep in Run; cbn [step] in Run.
  destruct (step p (exec p fuel) (findLoad 3) s) as [[sig mid]|err] eqn:Load; cbn [bind] in Run; [|discriminate].
  destruct (find_load_success p (exec p fuel) 3 s sig mid Load) as [raw [Read [Free|Live]]].
  - destruct Free as [Base [Signal State]]; subst sig mid; cbn [bind] in Run; inversion Run; subst r t.
    exists raw; split; [exact Read|left; auto].
  - destruct Live as [Base [Signal State]]; subst sig mid; fold (decodedState s raw) in Run.
    destruct (evalC (findKey 3) (decodedState s raw)) as [test|err] eqn:Test; cbn [bind] in Run; [|discriminate].
    destruct (find_key_success 3 (decodedState s raw) test Test) as [key [Key TestValue]].
    change (getZ (words (heap s) (tierA 3 (locals s 0))) (U (add (loadAddress s) (W 1)))=Some key) in Key.
    change (test=eqb key (locals s 7)) in TestValue.
    destruct test; cbn [bind step] in Run.
    + destruct (step p (exec p fuel) (literalFindCall name) (decodedState s raw)) as [[sig mid]|err] eqn:Call;
        cbn [bind] in Run; [|discriminate].
      destruct (literal_kind_find_call kind p name eqName fuel (decodedState s raw) sig mid Eq Lookup Call) as [Signal State].
      subst sig mid; cbn [bind step evalC evalCmp evalE literalKindMatchedState setLoc locals Nat.eqb] in Run.
      destruct (literalKindMatchAt kind (decodedState s raw)) eqn:Match.
      * rewrite one_zero_eqb in Run; cbn [negb bind] in Run; rewrite find_hit in Run; cbn [bind] in Run.
        injection Run as Signal State; subst r t.
        exists raw; split; [exact Read|right; split; [exact Base|exists key; split; [exact Key|left]]].
        split; [apply eqb_spec; symmetry; exact TestValue|split; [exact Match|split; [reflexivity|]]].
        unfold literalKindMatchedState; rewrite Match; reflexivity.
      * rewrite X64Words.eqb_refl in Run; cbn [negb bind] in Run; rewrite find_advance in Run.
        injection Run as Signal State; subst r t.
        exists raw; split; [exact Read|right; split; [exact Base|exists key; split; [exact Key|right]]].
        split; [right; exact Match|split; [reflexivity|right]].
        unfold literalKindMatchedState; rewrite Match; reflexivity.
    + rewrite find_advance in Run; injection Run as Signal State; subst r t.
      exists raw; split; [exact Read|right; split; [exact Base|exists key; split; [exact Key|right]]].
      split; [left; apply eqb_false; symmetry; exact TestValue|split; [reflexivity|left;reflexivity]].
Qed.
Print Assumptions literal_kind_step_success.
End AguaLArenaLiteralKindFindStep.
