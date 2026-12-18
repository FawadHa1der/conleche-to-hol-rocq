(** PureHistory is exactly the original VEnvDeclsWF restricted to four
    constructors. The environment of a successful trace is computed by
    the syntax of declarations alone. Validation is a separate step. *)
From Joint Require Export StratTrace.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Definition supportedDecl d :=
  match d with
  | VDAxiom _ | VDDef _ | VDOpaque _ | VDExample _ => True
  | _ => False
  end.

Definition preDecl E d :=
  match d with
  | VDAxiom cv => VConstantWF E (vcv_const cv)
  | VDDef dv | VDOpaque dv | VDExample dv => VDefValWF E dv
  | _ => False
  end.

Definition extendDecl E d :=
  match d with
  | VDAxiom cv => venv_add_const E (vcv_name cv) (vcv_const cv)
  | VDDef dv => option_map (fun F => venv_add_defeq F (vdef_to_defeq dv))
                  (venv_add_const E (vdv_name dv) (vdv_to_constant dv))
  | VDOpaque dv => venv_add_const E (vdv_name dv) (vdv_to_constant dv)
  | VDExample _ => Some E
  | _ => None
  end.

Fixpoint replayDecls ds :=
  match ds with
  | [] => Some venv_empty
  | d :: rest =>
    match replayDecls rest with
    | None => None
    | Some E => extendDecl E d
    end
  end.

Lemma pure_accepted {E ds} :
  PureHistory E ds -> Forall supportedDecl ds /\ VEnvDeclsWF ds E.
Proof.
  induction 1 as [|E ds cv F tr [ok hist] ct add|E ds dv F tr [ok hist] ct add|
    E ds dv F tr [ok hist] ct add|E ds dv tr [ok hist] ct].
  - split; constructor.
  - split; [now constructor|exact (VEnvDeclsWF_decl (VDeclWF_axiom ct add) hist)].
  - split; [now constructor|exact (VEnvDeclsWF_decl (VDeclWF_def ct add) hist)].
  - split; [now constructor|exact (VEnvDeclsWF_decl (VDeclWF_opaque ct add) hist)].
  - split; [now constructor|exact (VEnvDeclsWF_decl (VDeclWF_example ct) hist)].
Qed.

Theorem history_characterization E ds :
  PureHistory E ds <-> Forall supportedDecl ds /\ VEnvDeclsWF ds E.
Proof.
  split; [exact pure_accepted|]. intros [ok hist]. revert ok.
  induction hist as [|E F d ds step hist ih]; intro ok; [exact ph_empty|].
  inversion ok as [|? ? good tail]; subst. specialize (ih tail).
  destruct step; cbn [supportedDecl] in good; try contradiction;
    econstructor; eassumption.
Qed.

Lemma history_replay {E ds} :
  PureHistory E ds -> replayDecls ds = Some E.
Proof.
  induction 1 as [|E ds cv F tr ih ct add|E ds dv F tr ih ct add|
    E ds dv F tr ih ct add|E ds dv tr ih ct]; cbn [replayDecls]; [reflexivity|..];
    rewrite ih; cbn [extendDecl]; auto. now rewrite add.
Qed.

Lemma history_unique {E F ds} :
  PureHistory E ds -> PureHistory F ds -> E = F.
Proof. intros h k. pose proof (history_replay h). pose proof (history_replay k). congruence. Qed.

Lemma history_extension {E F ds d} :
  PureHistory E ds ->
  (preDecl E d /\ extendDecl E d = Some F <-> PureHistory F (d :: ds)).
Proof.
  intros tr. split.
  - destruct d as [cv|dv|dv|dv| | |]; intros [ok extend]; cbn [preDecl extendDecl] in *;
      try contradiction.
    + exact (ph_axiom tr ok extend).
    + destruct (venv_add_const E (vdv_name dv) (vdv_to_constant dv)) eqn:add; [|discriminate].
      injection extend as <-. exact (ph_def tr ok add).
    + exact (ph_opaque tr ok extend).
    + injection extend as <-. exact (ph_example tr ok).
  - intro full.
    destruct (history_step full) as [M [hm step]].
    assert (M = E) by exact (history_unique hm tr). subst M.
    pose proof (proj1 (pure_accepted full)) as ok.
    inversion ok as [|? ? good _]; subst.
    destruct step; cbn [supportedDecl] in good; try contradiction;
      cbn [preDecl extendDecl]; split; auto. now rewrite H0.
Qed.

Print Assumptions history_characterization.
Print Assumptions history_replay.
Print Assumptions history_unique.
Print Assumptions history_extension.
