(** Read raw requests against a selected prior dictionary and a
    common domain. The decision procedure computes a table and a
    fuel threshold without executing check_declarations. *)
From Stdlib Require Import List Arith Bool Lia.
From LeanPort Require Import Syntax Checker Declarations.
From Joint Require Import Arrows BottomView PrefixMatchAlias SeedTower ComposeData
  PickTable NeutralRead NeutralAdmit NeutralBatch.
From Joint Require PickRead StreamRead AppendPickBatch ComposeInfer.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.
Local Unset Lia Cache.

Definition title r :=
  match r with InputAxiom n _ _ _ | InputDefinition _ n _ _ _ _=>n | _=>NameAnon end.
Definition names prior rs := prior++map title rs.

Section Fixed.
Variables (ns:list name) (a:Arrows.tree).
Definition read i r :=
  match r with
  | InputAxiom n [] ty false=>
    if name_eqb n (at_name ns i) && StreamRead.same (D a) ty then Some None else None
  | InputDefinition h n ps ty v InputSafe=>
    option_map (@Some word) (PickRead.row ns a i (entry (definition h) n ps ty v))
  | _=>None
  end.

Lemma row i r o : separate ns ->
  (read i r=Some o <-> r=ask ns a i o /\ bound (length ns) o).
Proof.
  intro sep. split.
  - destruct r;try discriminate.
    + destruct l,b;try discriminate. cbn [read]. destruct (_ && _) eqn:hit;[|discriminate].
      rewrite andb_true_iff,StreamRead.exact in hit. destruct hit as [name ty].
      apply name_eqb_eq in name. intro done. injection done as <-. subst. split;constructor.
    + destruct i0;try discriminate.
      unfold read. destruct (PickRead.row _ _ _ _) as [w|] eqn:get;[|discriminate].
      apply PickRead.row_iff in get as [eq small];[|exact sep].
      intro done. injection done as <-. split;[|exact small]. injection eq. intros. subst. reflexivity.
  - intros [-> small]. destruct o as [w|].
    + unfold ask,request,submit,exposed,read.
      change (option_map (@Some word) (PickRead.row ns a i (node ns a i w))=Some (Some w)).
      rewrite (proj2 (@PickRead.row_iff ns a i _ w sep) (conj eq_refl small)). reflexivity.
    + unfold ask,submit,read. rewrite name_eqb_refl,(proj2 (StreamRead.exact (D a) _) eq_refl).
      reflexivity.
Qed.

Variable old:rows.
Fixpoint parse (rs:list input_decl) : option rows :=
  match rs with
  | []=>Some []
  | r::rest=>match parse rest with
    | Some xs=>option_map (fun o=>o::xs) (read (length (xs++old)) r)
    | None=>None
    end
  end.

Lemma back o xs :
  rev (requests ns a old (o::xs))=ask ns a (length (xs++old)) o::rev (requests ns a old xs).
Proof. cbn [requests]. rewrite rev_app_distr. reflexivity. Qed.
Lemma parse_ok rs more : separate ns ->
  (parse rs=Some more <->
   rs=rev (requests ns a old more) /\ Forall (bound (length ns)) more).
Proof.
  intro sep. split.
  - induction rs as [|r rs ih] in more|-*.
    + intro ok. injection ok as <-. split;constructor.
    + cbn [parse]. destruct (parse rs) as [xs|];[|discriminate].
      destruct (read _ r) as [o|] eqn:one;[|discriminate]. intro yes. injection yes as <-.
      destruct (ih xs eq_refl) as [-> small].
      apply row in one as [-> ok];[|assumption]. rewrite back. split;[reflexivity|now constructor].
  - intros [-> ok]. induction ok as [|o xs small _ ih];[reflexivity|].
    rewrite back. cbn [parse]. rewrite ih,(proj2 (@row _ _ o sep) (conj eq_refl small)). reflexivity.
Qed.
Fixpoint order (more:rows) :=
  match more with
  | []=>true
  | o::xs=>order xs && match o with
    | None=>true
    | Some w=>forallb (fun i=>i<?length (xs++old)) w
    end
  end.
Lemma order_ok more : order more=true <-> ordered old more.
Proof.
  induction more as [|[w|] xs ih];[split;constructor| |];
    cbn [order ordered bound];rewrite andb_true_iff,ih,?ComposeInfer.inside;tauto.
Qed.
Lemma count more : length (requests ns a old more)=length more.
Proof.
  induction more as [|o xs ih];[reflexivity|].
  cbn [requests]. rewrite length_app,ih. cbn [length];lia.
Qed.
End Fixed.

Definition inspect prior a env rs :=
  let ns:=names prior rs in let n:=length prior in
  if PickRead.unique ns && AppendPickBatch.gates ns env n (length ns) then
    match NeutralRead.prefix ns a env n with
    | Some old=>match parse ns a old (rev rs) with
      | Some more=>if order old more then Some (limit a more,install ns a env old more) else None
      | None=>None end
    | None=>None end
  else None.
Definition run f prior a env rs :=
  match inspect prior a env rs with
  | Some (k,out)=>if k<=?f then Some out else None
  | None=>None end.

Definition grammar prior a env rs :=
  let ns:=names prior rs in separate ns /\
    exists old more,length old=length prior /\ visible ns a env old /\
      rs=requests ns a old more /\ Forall (bound (length ns)) more.

Lemma size prior a old rs more :
  length old=length prior -> rs=requests (names prior rs) a old more ->
  length (more++old)=length (names prior rs).
Proof.
  intros len data. pose proof (f_equal (@length _) data) as n.
  rewrite count in n. unfold names. rewrite !length_app,length_map. lia.
Qed.

Theorem exact f prior a env rs out : run f prior a env rs=Some out <->
  grammar prior a env rs /\ check_declarations f env rs=Accept out.
Proof.
  unfold run,inspect,grammar. set (ns:=names prior rs). cbn zeta.
  assert (le:length prior<=length ns) by (unfold ns,names;rewrite length_app;lia).
  split.
  - destruct (_ && _) eqn:ready;[|discriminate].
    apply andb_true_iff in ready as [sep guards]. apply PickRead.dictionary in sep.
    apply AppendPickBatch.gates_ok in guards as [clear free].
    destruct (NeutralRead.prefix ns a env (length prior)) as [old|] eqn:read;[|discriminate].
    apply NeutralRead.recover in read as [len vis];try assumption.
    destruct (parse ns a old (rev rs)) as [more|] eqn:parsed;[|discriminate].
    destruct (order old more) eqn:ok;[|discriminate].
    destruct (Nat.leb_spec (limit a more) f);[|discriminate].
    intro yes. injection yes as <-. apply order_ok in ok.
    apply parse_ok in parsed as [back' small];[|assumption].
    apply (f_equal (@rev _)) in back'. rewrite !rev_involutive in back'.
    pose proof (@size prior a old rs more len back') as total.
    split;[split;[assumption|now exists old,more]|].
    rewrite back',(@NeutralBatch.public ns a env old more f _ sep vis total small),len. auto 6.
  - intros [[sep (old & more & len & vis & data & small)] yes].
    pose proof (@size prior a old rs more len data) as total.
    rewrite data,(@NeutralBatch.public ns a env old more f _ sep vis total small),len in yes.
    destruct yes as [clear [free [ok [room ->]]]].
    rewrite (proj2 (PickRead.dictionary ns) sep),
      (proj2 (AppendPickBatch.gates_ok _ _ _ _) (conj clear free)),
      (proj2 (@NeutralRead.recover ns a env _ old sep le) (conj len vis)),
      (proj2 (@parse_ok ns a old _ more sep) (conj (f_equal (@rev _) data) small)),
      (proj2 (order_ok _ _) ok). cbn [andb]. now rewrite (proj2 (Nat.leb_le _ _) room).
Qed.

Print Assumptions row.
Print Assumptions back.
Print Assumptions parse_ok.
Print Assumptions order_ok.
Print Assumptions count.
Print Assumptions size.
Print Assumptions exact.
