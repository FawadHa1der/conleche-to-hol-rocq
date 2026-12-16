(** The export syntax has no constructor for a free variable.
    A successful child lookup reads the existing expression table.
    Bound variables remain unrestricted. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool Strings.String.
From ConLeche Require Import Syntax Frontend ScanTypes Scan ExportC.
Import ListNotations ScanTypes.
Open Scope string_scope.
Open Scope nat_scope.
Unset Implicit Arguments.
Module ExportValueFvars.
Definition noFvars (d : Declaration) : Prop :=
  match d with
  | DeclDefn _ e _ | DeclThm _ e | DeclOpaque _ e => hasFvar e = false
  | _ => True
  end.
Definition Table (t : list (nat * Expr)) :=
  forall i e, table_get t i = Some e -> hasFvar e = false.
Definition Valid st := Table (st_exprs st) /\ Forall noFvars (st_decls st).
Definition Resolves L :=
  forall i e, ExportC.expr L i = inr e -> hasFvar e = false.
Lemma initial : Valid StateD_init.
Proof. split; [intros i e Eq;discriminate|constructor]. Qed.
Lemma push t i e : Table t -> hasFvar e = false -> Table ((i,e)::t).
Proof.
  intros Old Good j x Read. cbn [table_get] in Read.
  destruct (i =? j);[injection Read as Eq;subst x;exact Good|exact (Old _ _ Read)].
Qed.
Lemma resolves st : Table (st_exprs st) -> Resolves (ExportC.stateLk st).
Proof.
  intros Good i e. change (ExportC.lookup ExportC.Expressions (st_exprs st) i = inr e ->
    hasFvar e = false). unfold ExportC.lookup.
  destruct (table_get (st_exprs st) i) as [x|] eqn:Read;[|discriminate].
  intro Eq. injection Eq as Same. subst x. exact (Good _ _ Read).
Qed.
Lemma bind_value A B (r : ExportC.Result A) (k : A -> ExportC.Result B) value :
  ExportC.bind r k = inr value -> exists x, r = inr x /\ k x = inr value.
Proof.
  destruct r as [err|x];[discriminate|]. intro H. exists x. exact (conj eq_refl H).
Qed.
Arguments bind_value {A B r k value} _.
Lemma expression L recd e :
  Resolves L -> ExportC.exprOf L recd = inr e -> hasFvar e = false.
Proof.
  intros Good Run. destruct recd as [n|u|i us|f a|t b|t b|t v b|n j p|n|s];
    cbn [ExportC.exprOf] in Run.
  - injection Run as Eq. subst e. reflexivity.
  - destruct (bind_value Run) as [l [_ End]]. injection End as Eq. subst e. reflexivity.
  - destruct (bind_value Run) as [name [_ More]].
    destruct (bind_value More) as [levels [_ End]]. injection End as Eq. subst e. reflexivity.
  - destruct (bind_value Run) as [x [F More]].
    destruct (bind_value More) as [y [A End]]. injection End as Eq. subst e.
    cbn [hasFvar]. rewrite (Good _ _ F),(Good _ _ A). reflexivity.
  - destruct (bind_value Run) as [x [T More]].
    destruct (bind_value More) as [y [B End]]. injection End as Eq. subst e.
    cbn [hasFvar]. rewrite (Good _ _ T),(Good _ _ B). reflexivity.
  - destruct (bind_value Run) as [x [T More]].
    destruct (bind_value More) as [y [B End]]. injection End as Eq. subst e.
    cbn [hasFvar]. rewrite (Good _ _ T),(Good _ _ B). reflexivity.
  - destruct (bind_value Run) as [x [T More]].
    destruct (bind_value More) as [y [V Rest]].
    destruct (bind_value Rest) as [z [B End]]. injection End as Eq. subst e.
    cbn [hasFvar]. rewrite (Good _ _ T),(Good _ _ V),(Good _ _ B). reflexivity.
  - destruct (bind_value Run) as [name [_ More]].
    destruct (bind_value More) as [x [P End]]. injection End as Eq. subst e.
    exact (Good _ _ P).
  - injection Run as Eq. subst e. reflexivity.
  - destruct (Scan.decodeUTF8 s); [|discriminate]. injection Run as Eq. subst e. reflexivity.
Qed.
Lemma declaration L recd d :
  Resolves L -> ExportC.declOf L recd = inr d -> noFvars d.
Proof.
  intros Good Run. destruct recd as [c unsafe|c v h safety|c v|c v unsafe|c kind|tys cts rcs];
    cbn [ExportC.declOf] in Run.
  - destruct (bind_value Run) as [cv [_ End]].
    cbv beta in End. destruct unsafe; [discriminate|]. injection End as Eq. subst d. exact I.
  - destruct (bind_value Run) as [cv [_ More]].
    cbv beta in More. destruct (NameComponent_eqb safety (ScanTypes.bytes "safe")); [|discriminate].
    destruct (bind_value More) as [e [Read End]]. injection End as Eq. subst d.
    exact (Good _ _ Read).
  - destruct (bind_value Run) as [cv [_ More]].
    destruct (bind_value More) as [e [Read End]]. injection End as Eq. subst d.
    exact (Good _ _ Read).
  - destruct (bind_value Run) as [cv [_ More]].
    cbv beta in More. destruct unsafe; [discriminate|]. destruct (bind_value More) as [e [Read End]].
    injection End as Eq. subst d. exact (Good _ _ Read).
  - destruct (bind_value Run) as [cv [_ More]].
    destruct (bind_value More) as [q [_ End]]. injection End as Eq. subst d. exact I.
  - destruct (bind_value Run) as [order [_ More]].
    unfold ExportC.indBlockOf in More.
    destruct (bind_value More) as [types [_ Ctors]].
    destruct (bind_value Ctors) as [ctors [_ Recs]].
    destruct (bind_value Recs) as [recs [_ End]]. injection End as Eq. subst d. exact I.
Qed.
Lemma apply_line st recd next :
  Valid st -> ExportC.applyLine st recd = inr next -> Valid next.
Proof.
  intros [Exprs Decls] Run. destruct recd as [i r|i r|i r|r| |];unfold ExportC.applyLine in Run.
  - destruct (bind_value Run) as [n [_ More]]. destruct (bind_value More) as [u [_ End]].
    injection End as Eq. subst next. exact (conj Exprs Decls).
  - destruct (bind_value Run) as [u [_ More]]. destruct (bind_value More) as [l [_ End]].
    injection End as Eq. subst next. exact (conj Exprs Decls).
  - destruct (bind_value Run) as [u [_ More]]. destruct (bind_value More) as [e [Built End]].
    injection End as Eq. subst next. split;[|exact Decls].
    exact (push _ i _ Exprs (expression _ _ _ (resolves _ Exprs) Built)).
  - destruct (bind_value Run) as [d [Built End]]. injection End as Eq. subst next.
    split; [exact Exprs|]. cbn [st_decls]. apply Forall_app. split;[exact Decls|].
    constructor; [exact (declaration _ _ _ (resolves _ Exprs) Built)|constructor].
  - injection Run as Eq. subst next. exact (conj Exprs Decls).
  - injection Run as Eq. subst next. exact (conj Exprs Decls).
Qed.
Theorem lines records st final :
  Valid st -> ExportC.parseLines st records = inr final -> Valid final.
Proof.
  revert st. induction records as [|record records IH]; intros st Good Run.
  - injection Run as Eq. subst final. exact Good.
  - cbn [ExportC.parseLines] in Run.
    destruct (Scan.scanRecord record) as [r rest|tag rest]; [|discriminate].
    destruct (bind_value Run) as [next [Applied Tail]].
    exact (IH next (apply_line _ _ _ Good Applied) Tail).
Qed.
End ExportValueFvars.
