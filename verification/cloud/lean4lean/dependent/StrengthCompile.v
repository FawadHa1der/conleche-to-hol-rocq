(** Compile a whole declaration history and a typed conversion problem
    into one term of the empty signature. Compilation invokes no typing,
    reduction or conversion search. The only semantic comparison used in
    forming the finite instance tables is equality of universe levels.
    A successful output is definitionally the fixed proposition ⊥.
    An unsuccessful one has no type at all. *)
From Joint Require Export StrengthObligation StrengthQuery.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Local Abbreviation E := venv_empty.

Fixpoint historyBound ds :=
  match ds with
  | [] => 0
  | d :: rest => Nat.max (declarationBound d) (historyBound rest)
  end.
Definition compileBound ds U := Nat.max U (historyBound ds).

Fixpoint historyChecks ds :=
  match ds with
  | [] => strat_bottom
  | d :: rest =>
    together (historyChecks rest)
      (sanitize (declarationBound d) (declarationForm rest d))
  end.

Theorem historyChecks_exact ds M :
  historyBound ds <= M -> forall F, replayDecls ds = Some F ->
  (Form M (historyChecks ds) <-> PureHistory F ds).
Proof.
  induction ds as [|d ds ih]; intros le F run.
  - injection run as <-. split; [intro; exact ph_empty|].
    intro. exists VLZero. apply strat_bottom_typed.
  - cbn [replayDecls] in run.
    destruct (replayDecls ds) as [D|] eqn:prior; [|discriminate].
    cbn [historyBound] in le. apply Nat.max_lub_iff in le as [ld ls].
    cbn [historyChecks]. rewrite together_exact, (@sanitize_exact _ _ _ ld).
    rewrite (ih ls D eq_refl). split.
    + intros [hist hd]. apply (proj1 (history_extension hist)).
      exact (conj (proj1 (declarationForm_exact d hist) hd) run).
    + intro hist. destruct (history_step hist) as [G [hg _]].
      assert (D = G) by (pose proof (history_replay hg); congruence).
      subst G. split; [exact hg|].
      exact (proj2 (declarationForm_exact d hg)
        (proj1 (proj2 (history_extension hg) hist))).
Qed.

Definition auditBody ds U A :=
  match replayDecls ds with
  | Some _ => together (historyChecks ds) (sanitize U (lowerForm ds U A))
  | None => clash
  end.

Theorem auditBody_exact ds U A :
  Form (compileBound ds U) (auditBody ds U A) <->
  exists F, PureHistory F ds /\ VIsType F U [] A.
Proof.
  unfold auditBody, compileBound. destruct (replayDecls ds) as [F|] eqn:run.
  - rewrite together_exact, (@historyChecks_exact _ _ (Nat.le_max_r _ _) _ run),
      (@sanitize_exact _ _ _ (Nat.le_max_l _ _)).
    split.
    + intros [hist ha]. exists F. exact (conj hist (proj1 (lowerForm_exact U A hist) ha)).
    + intros [D [hist ha]].
      assert (F = D) by (pose proof (history_replay hist); congruence).
      subst D. exact (conj hist (proj2 (lowerForm_exact U A hist) ha)).
  - split; [intro bad; contradiction (clash_invalid bad)|].
    intros [F [hist _]]. pose proof (history_replay hist). congruence.
Qed.

Definition compileForm ds U A :=
  closeObligation (compileBound ds U) (auditBody ds U A).

Lemma compileForm_complete ds U A :
  (exists F, PureHistory F ds /\ VIsType F U [] A) ->
  VIsDefEq E (compileBound ds U) [] (compileForm ds U A) strat_bottom (VSort VLZero).
Proof.
  intro ok. exact (close_complete (proj2 (auditBody_exact ds U A) ok)).
Qed.

Lemma compileForm_sound ds U A :
  VExprWF E (compileBound ds U) [] (compileForm ds U A) ->
  exists F, PureHistory F ds /\ VIsType F U [] A.
Proof.
  intro ok. exact (proj1 (auditBody_exact ds U A) (close_sound ok)).
Qed.

Definition compileTyped ds U G T x y :=
  compileForm ds U (NestClassGuard.test G T x y).

Theorem compileTyped_clean ds U G T x y :
  Clean (compileBound ds U) (compileTyped ds U G T x y).
Proof. apply close_clean. Qed.

Theorem compileTyped_sound ds U G T x y :
  VExprWF E (compileBound ds U) [] (compileTyped ds U G T x y) ->
  ValidRequest ds U G (ConvertAt x y T).
Proof.
  intro ok. destruct (compileForm_sound ok) as [F [hist typed]].
  destruct (pure_accepted hist) as [supported trace]. split; [exact supported|].
  exists F. split; [exact trace|].
  exact (proj1 (@test_isType F (history_pure hist) U G T x y) typed).
Qed.

Theorem compileTyped_complete ds U G T x y :
  ValidRequest ds U G (ConvertAt x y T) ->
  VIsDefEq E (compileBound ds U) [] (compileTyped ds U G T x y) strat_bottom (VSort VLZero).
Proof.
  intros [supported [F [trace eq]]].
  pose proof (proj2 (history_characterization F ds) (conj supported trace)) as hist.
  apply compileForm_complete. exists F. split; [exact hist|].
  exact (proj2 (@test_isType F (history_pure hist) U G T x y) eq).
Qed.

Theorem compileTyped_exact ds U G T x y :
  VHasType E (compileBound ds U) [] (compileTyped ds U G T x y) (VSort VLZero) <->
  Forall supportedDecl ds /\
  exists F, VEnvDeclsWF ds F /\ VCtxWF F U G /\ VIsDefEq F U G x y T.
Proof.
  split.
  - intro ok. exact (compileTyped_sound (ex_intro _ _ ok)).
  - intro eq. exact (VIsDefEq_refl_l (@compileTyped_complete ds U G T x y eq)).
Qed.

Corollary compileTyped_typed ds U G T x y :
  VExprWF E (compileBound ds U) [] (compileTyped ds U G T x y) <->
  ValidRequest ds U G (ConvertAt x y T).
Proof.
  split; [apply compileTyped_sound|].
  intro ok. exists (VSort VLZero). exact (VIsDefEq_refl_l (compileTyped_complete ok)).
Qed.

Corollary compileTyped_bottom ds U G T x y :
  VIsDefEq E (compileBound ds U) [] (compileTyped ds U G T x y)
    strat_bottom (VSort VLZero) <-> ValidRequest ds U G (ConvertAt x y T).
Proof.
  split; [|apply compileTyped_complete].
  intro eq. exact (compileTyped_sound (ex_intro _ _ (VIsDefEq_refl_l eq))).
Qed.

Print Assumptions historyChecks_exact.
Print Assumptions auditBody_exact.
Print Assumptions compileTyped_clean.
Print Assumptions compileTyped_sound.
Print Assumptions compileTyped_complete.
Print Assumptions compileTyped_exact.
Print Assumptions compileTyped_typed.
Print Assumptions compileTyped_bottom.
