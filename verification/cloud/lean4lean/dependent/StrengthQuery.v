(** Entry point on raw data, including the declarations. Neither a
    PureHistory certificate nor an environment is required. Declarations
    are listed newest first as in LeanPort's VEnvDeclsWF. *)
From Joint Require Export StrengthAsk StratReplayRun.
From Joint Require Import StrengthDecSearch.
Set Implicit Arguments.
Unset Strict Implicit.

Definition ValidRequest ds U G q :=
  Forall supportedDecl ds /\
  exists E, VEnvDeclsWF ds E /\ VCtxWF E U G /\ requested E U G q.

(** The explicit match keeps call-by-value implementations from
    lowering queries through a rejected declaration history. *)
Definition queryRun ds n U G q :=
  match historyRun ds n with
  | Some (Some _) => requestRun ds n U G q
  | Some None => Some false
  | None => None
  end.

Lemma queryRun_opt ds n U G q :
  queryRun ds n U G q =
  optAnd (accepted (historyRun ds n)) (requestRun ds n U G q).
Proof. unfold queryRun. destruct (historyRun ds n) as [[|]|]; reflexivity. Qed.

Theorem queryRun_stable {ds n m U G q} :
  n <= m -> Above (queryRun ds n U G q) (queryRun ds m U G q).
Proof.
  intro le. rewrite !queryRun_opt. apply above_optAnd.
  - exact (above_accepted (historyRun_stable le)).
  - exact (requestRun_stable le).
Qed.

Lemma queryRun_mono {ds n m U G q b} :
  queryRun ds n U G q = Some b -> n <= m -> queryRun ds m U G q = Some b.
Proof. intros h le. exact (queryRun_stable le h). Qed.

Lemma settles_pointwise {r s P} :
  (forall n, r n = s n) -> Settles s P -> Settles r P.
Proof.
  intros same [b [k [run spec]]]. exists b, k. split; [|exact spec].
  intros n le. rewrite same. exact (run n le).
Qed.

Theorem queryRun_complete ds U G q :
  Settles (fun n => queryRun ds n U G q) (ValidRequest ds U G q).
Proof.
  set (P := exists E, PureHistory E ds).
  apply (settles_iff (P:=P /\ ValidRequest ds U G q)).
  - apply (settles_pointwise (fun n => queryRun_opt ds n U G q)).
    apply (settles_and (decides_accept (historyRun_complete ds))).
    intros [E tr]. apply (settles_iff (@requestRun_complete E ds U G q tr)).
    split.
    + intro good. destruct (pure_accepted tr) as [ok hist].
      split; [exact ok|]. exists E. now split.
    + intros [ok [F [hist good]]].
      assert (E = F) by exact (history_unique tr
        (proj2 (history_characterization F ds) (conj ok hist))).
      now subst F.
  - split; [apply proj2|]. intro good. split; [|exact good].
    destruct good as [ok [E [hist _]]]. exists E.
    exact (proj2 (history_characterization E ds) (conj ok hist)).
Qed.

Theorem queryRun_exact {ds n U G q b} :
  queryRun ds n U G q = Some b -> (b = true <-> ValidRequest ds U G q).
Proof.
  exact (settles_sound (queryRun_complete ds U G q) (fun _ _ _ => queryRun_mono)).
Qed.

Definition decide_request ds U G q :
  {ValidRequest ds U G q} + {~ ValidRequest ds U G q} :=
  settles_dec (queryRun_complete ds U G q) (fun _ _ _ => queryRun_mono).

Corollary queryRun_result {ds n U G q} :
  queryRun ds n U G q = Some true ->
  forall E, VEnvDeclsWF ds E -> VCtxWF E U G /\ requested E U G q.
Proof.
  intros run E hist.
  destruct (proj1 (queryRun_exact run) eq_refl) as [ok [F [hist' good]]].
  assert (E = F) by exact (history_unique
    (proj2 (history_characterization E ds) (conj ok hist))
    (proj2 (history_characterization F ds) (conj ok hist'))).
  now subst F.
Qed.

Corollary queryRun_refutes {ds n U G q} :
  Forall supportedDecl ds ->
  queryRun ds n U G q = Some false ->
  forall E, VEnvDeclsWF ds E -> VCtxWF E U G -> ~ requested E U G q.
Proof.
  intros ok run E hist wg result.
  discriminate (proj2 (queryRun_exact run)
    (conj ok (ex_intro _ E (conj hist (conj wg result))))).
Qed.

Corollary queryRun_iff {ds n U G q b E} :
  Forall supportedDecl ds -> VEnvDeclsWF ds E -> VCtxWF E U G ->
  queryRun ds n U G q = Some b -> (b = true <-> requested E U G q).
Proof.
  intros ok hist wg run. split.
  - intros ->. exact (proj2 (queryRun_result run hist)).
  - intro answer. exact (proj2 (queryRun_exact run)
      (conj ok (ex_intro _ E (conj hist (conj wg answer))))).
Qed.

Print Assumptions queryRun_iff.
Print Assumptions queryRun_complete.
Print Assumptions queryRun_exact.
Print Assumptions decide_request.
Print Assumptions queryRun_result.
Print Assumptions queryRun_refutes.
