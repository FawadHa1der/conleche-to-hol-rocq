(** Compositional propagation of generated expression errors through precise
    register allocation, using the already proved successful execution of a
    preceding child. The source state stays fixed while machine registers vary. *)
From Stdlib Require Import Lists.List Strings.String.
From ConLeche Require Import X64 X64RegFrame X64RegisterExit AguaL AguaLTemps AguaLErrorFacts
  AguaLExprFacts AguaLGen AguaLGenObserve AguaLGenContract AguaLGenCorrect AguaLGenFramedErrorContract.
Import ListNotations X64 X64RegFrame X64RegisterExit AguaLTemps AguaLErrorFacts AguaLExprFacts
  AguaLGen AguaLGenObserve AguaLGenContract AguaLGenCorrect AguaLGenFramedErrorContract.
Set Implicit Arguments.
Module AguaLGenErrorFrameCompose.
Definition Fails e l := exists err,AguaL.evalE e l=AguaL.Error err.
Lemma simple_not_fails e l : isSimple e=true -> ~Fails e l.
Proof. intros S [err E]; eapply simple_no_error; eauto. Qed.
Lemma binary_fails op a b l err : AguaL.evalE (AguaL.Binary op a b) l=AguaL.Error err -> Fails a l \/ Fails b l.
Proof.
  cbn [AguaL.evalE]; destruct (AguaL.evalE a l) eqn:A;
    [destruct (AguaL.evalE b l) eqn:B; [discriminate|intros; right; eexists; exact B]|intros; left; eexists; exact A].
Qed.
Lemma compare_fails op a b l err : AguaL.evalE (AguaL.CmpW op a b) l=AguaL.Error err -> Fails a l \/ Fails b l.
Proof.
  cbn [AguaL.evalE]; destruct (AguaL.evalE a l) eqn:A;
    [destruct (AguaL.evalE b l) eqn:B; [discriminate|intros; right; eexists; exact B]|intros; left; eexists; exact A].
Qed.
Theorem generated_error_suffix c w l root a dst fr d ca suffix :
  FramedErrorCorrect c w l a -> Fails a l -> gen c a dst fr=Some ca -> Pre c w l d root dst fr ->
  Facts (core c) w l d a -> RegSafe (core c) a (allowed dst fr) -> Layouts (core c) a -> Analysis c l ->
  RegExits (ca++suffix) "ca_error"%string (allowed dst fr) d.
Proof.
  intros IH [err E] G P F S L Analysis; apply reg_exits_suffix; eapply IH;
    [exact G|exact E|exact (pre_initial_child a P F S)|exact L|exact Analysis].
Qed.
Theorem generated_pair_error c w l root a b dst fr ra rsa rb rsb d ca cb suffix :
  FramedErrorCorrect c w l a -> FramedErrorCorrect c w l b -> (Fails a l \/ Fails b l) ->
  gen c a ra rsa=Some ca -> gen c b rb rsb=Some cb -> Pre c w l d root dst fr ->
  Facts (core c) w l d a -> Facts (core c) w l d b ->
  RegSafe (core c) a (allowed dst fr) -> RegSafe (core c) b (allowed dst fr) ->
  Layouts (core c) a -> Layouts (core c) b -> Analysis c l ->
  NoDup (ra::rsa) -> NoDup (rb::rsb) ->
  (forall r,allowed ra rsa r -> allowed dst fr r) -> (forall r,allowed rb rsb r -> allowed dst fr r) ->
  RegExits (ca++cb++suffix) "ca_error"%string (allowed dst fr) d.
Proof.
  intros IHA IHB Failure GA GB P FA FB SA SB LA LB Analysis NDA NDB SubA SubB.
  assert (PA : Pre c w l d a ra rsa).
  { eapply pre_child; [exact P|exact NDA|exact SubA|exact FA|exact SA|apply rf_refl]. }
  unfold Fails in Failure; destruct (AguaL.evalE a l) as [va|errA] eqn:EA.
  - assert (BadB : Fails b l) by (destruct Failure as [[err H]|H]; [discriminate|exact H]).
    destruct BadB as [errB EB].
    eapply reg_exits_prefix; [exact (@gen_correct c w l a LA ra rsa d va ca GA EA PA)|].
    intros da VA; assert (Root : RegFrame (allowed dst fr) d da) by (eapply rf_weaken; [exact SubA|exact (rv_frame VA)]).
    split; [exact Root|]. apply reg_exits_suffix; eapply reg_exits_weaken; [exact SubB|]. eapply IHB; [exact GB|exact EB| |exact LB|exact Analysis].
    eapply pre_child; [exact P|exact NDB|exact SubB|exact FB|exact SB|exact Root].
  - apply reg_exits_suffix; eapply reg_exits_weaken; [exact SubA|]. eapply IHA; [exact GA|exact EA|exact PA|exact LA|exact Analysis].
Qed.
Print Assumptions generated_pair_error.
End AguaLGenErrorFrameCompose.
