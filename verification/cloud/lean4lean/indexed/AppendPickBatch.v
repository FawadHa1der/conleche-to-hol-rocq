(** A raw-batch recognizer against a mixed prefix. Its inputs are
    the selected prefix names in order, domain, existing environment,
    raw requests and fuel. No prefix graph or row offsets are supplied. *)
From Stdlib Require Import List Arith Bool Lia.
From LeanPort Require Import Syntax Checker Declarations.
From Joint Require Import Arrows BottomView PrefixMatchAlias SeedTower ComposeData
  PickTable MotiveDeclHistory.
From Joint Require PickAdmit PickCert PickRead ComposeAdmit ComposeInfer StreamRead StreamReadRequest.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.
Local Unset Lia Cache.

From Joint Require Import AppendPickCore.
From Joint Require AppendPickAdmit.

Section Parser.
Variable old:graph.

Lemma back ns a w gs :
  rev (requests ns a old (w::gs))=request ns a (length (gs++old)) w::rev (requests ns a old gs).
Proof. cbn [requests]. rewrite rev_app_distr. reflexivity. Qed.

Lemma decode ns a gs rs :
  StreamReadRequest.decode rs=Some (install ns a [] old gs) <-> rs=rev (requests ns a old gs).
Proof.
  split.
  - induction gs as [|w gs ih] in rs|-*;destruct rs as [|r rs];try discriminate;try reflexivity.
    + destruct r;try discriminate. cbn [StreamReadRequest.decode].
      destruct i;try discriminate;destruct (StreamReadRequest.decode rs);discriminate.
    + rewrite back. destruct r;try discriminate. cbn [StreamReadRequest.decode].
      destruct i;try discriminate. destruct (StreamReadRequest.decode rs) eqn:read;[|discriminate].
      intro done. cbn [option_map install node exposed entry] in done.
      injection done. intros. subst. f_equal. now apply ih.
  - intros ->. induction gs as [|w gs ih];[reflexivity|].
    rewrite back. cbn [request exposed submit StreamReadRequest.decode]. now rewrite ih.
Qed.

Lemma length_install ns a more : length (install ns a [] old more)=length more.
Proof. induction more;cbn [length install];auto. Qed.

Fixpoint parse ns a (env:environment) :=
  match env with
  | []=>Some []
  | d::xs=>
    match parse ns a xs,PickRead.row ns a (length xs+length old) d with
    | Some gs,Some w=>if ComposeAdmit.test (length xs+length old) w then Some (w::gs) else None
    | _,_=>None
    end
  end.

Lemma parse_ok ns a env gs : valid old -> separate ns ->
  (parse ns a env=Some gs <-> env=install ns a [] old gs /\ valid (gs++old) /\ Forall (below (length ns)) gs).
Proof.
  intros good sep. split.
  - induction env as [|d xs ih] in gs|-*.
    + intro yes. injection yes as <-. split;[reflexivity|]. split;[exact good|constructor].
    + cbn [parse]. destruct (parse ns a xs) as [ys|] eqn:prior;[|discriminate].
      destruct (PickRead.row ns a (length xs+length old) d) as [w|] eqn:read;[|discriminate].
      destruct (ComposeAdmit.test (length xs+length old) w) eqn:ok;[|discriminate].
      intro yes. injection yes as <-. destruct (ih ys eq_refl) as [-> [validity small]].
      rewrite length_install,<-length_app in read,ok. apply PickRead.row_iff in read as [-> bound];[|exact sep].
      split;[reflexivity|]. split;[split;[now apply ComposeInfer.inside|assumption]|now constructor].
  - intros [-> [ok small]]. induction small as [|w xs bound _ ih];[reflexivity|].
    cbn [install parse]. rewrite (ih (proj2 ok)),length_install,<-length_app.
    rewrite (proj2 (@PickRead.row_iff ns a (length (xs++old)) _ w sep) (conj eq_refl bound)).
    unfold ComposeAdmit.test. now rewrite (proj2 (ComposeInfer.inside (length (xs++old)) w) (proj1 ok)).
Qed.

End Parser.

Lemma names ns a old more : length (more++old)<=length ns ->
  firstn (length old) ns ++ rev (map decl_name (install ns a [] old more))=
    firstn (length (more++old)) ns.
Proof.
  induction more as [|w xs ih];[intro;now rewrite app_nil_r|].
  cbn [List.app length]. intro le. cbn [install map decl_name node entry exposed rev].
  rewrite app_assoc,ih,PickCert.prefix by lia. reflexivity.
Qed.

Definition guard env n :=
  match find_decl n env with None=>negb (name_mem n reserved_names) | Some _=>false end.

Fixpoint gates ns env lo hi :=
  match hi with
  | 0=>true
  | S j=>if lo<=?j then gates ns env lo j && guard env (at_name ns j) else true
  end.

Lemma gates_ok ns env lo hi : gates ns env lo hi=true <->
  clear_at ns env lo hi /\ range ns lo hi PickAdmit.ordinary.
Proof.
  unfold clear_at,range,PickAdmit.ordinary.
  induction hi as [|j ih];[split;[intro;split;intros;lia|reflexivity]|].
  cbn [gates]. destruct (Nat.leb_spec lo j);[|split;[intro;split;intros;lia|reflexivity]].
  rewrite andb_true_iff,ih. unfold guard.
  split.
  - intros [[left right] last].
    destruct (find_decl _ _) eqn:hit;[discriminate|]. apply negb_true_iff in last.
    split;intros i le lt;destruct (Nat.eq_dec i j) as [->|ne];try assumption.
    + apply left;lia.
    + apply right;lia.
  - intros [left right]. rewrite left,right by lia.
    split;[split;intros;[apply left|apply right];lia|reflexivity].
Qed.

Definition run f prior a env rs :=
  match PickRead.accept prior a env,StreamReadRequest.decode (rev rs) with
  | Some old,Some rows=>
    let ns:=prior ++ rev (map decl_name rows) in
    if PickRead.unique ns && gates ns env (length old) (length ns) then
      match parse old ns a rows with
      | Some more=>if ComposeAdmit.limit a more<=?f then Some (install ns a env old more) else None
      | None=>None
      end
    else None
  | _,_=>None
  end.

Definition grammar prior a env rs := exists ns old more,
  prior=firstn (length old) ns /\ PickRead.accept prior a env=Some old /\
  length (more++old)=length ns /\ Forall (below (length ns)) more /\ rs=requests ns a old more.

Theorem public f prior a env rs out : run f prior a env rs=Some out <->
  grammar prior a env rs /\ check_declarations f env rs=Accept out.
Proof.
  unfold run. split.
  - destruct (PickRead.accept prior a env) as [old|] eqn:start;[|discriminate].
    destruct (StreamReadRequest.decode (rev rs)) as [rows|] eqn:data;[|discriminate].
    remember (prior ++ rev (map decl_name rows)) as ns.
    destruct (_ && _) eqn:ok;[|discriminate].
    apply andb_true_iff in ok as [sep guards]. apply PickRead.dictionary in sep.
    apply gates_ok in guards as [absent free].
    destruct (parse old ns a rows) as [more|] eqn:parsed;[|discriminate].
    destruct (Nat.leb_spec (ComposeAdmit.limit a more) f);[|discriminate].
    intro yes. injection yes as <-.
    destruct (proj1 (@PickRead.slice prior a env old) start) as [_ [len [good _]]].
    assert (prefix: prior=firstn (length old) ns).
    { rewrite Heqns,len,firstn_app,firstn_all,Nat.sub_diag. now rewrite app_nil_r. }
    apply parse_ok in parsed as [-> [validity bound]];try assumption.
    assert (size:length (more++old)=length ns).
    { rewrite Heqns,!length_app,length_rev,length_map,length_install. lia. }
    apply decode in data. apply (f_equal (@rev _)) in data. rewrite !rev_involutive in data.
    subst rs. split;[now exists ns,old,more|].
    rewrite prefix in start. rewrite (@AppendPickAdmit.public ns a env old more f _ size bound start).
    auto 8.
  - intros [(ns & old & more & -> & start & size & bound & ->) yes].
    rewrite (@AppendPickAdmit.public ns a env old more f _ size bound start) in yes.
    destruct yes as [sep [absent [free [validity [room ->]]]]].
    rewrite start,(proj2 (@decode old ns a more _) eq_refl).
    rewrite names,size,firstn_all by lia.
    rewrite (proj2 (PickRead.dictionary ns) sep),(proj2 (gates_ok _ _ _ _) (conj absent free)).
    apply PickRead.slice in start as [_ [_ [good _]]].
    rewrite (proj2 (@parse_ok old ns a _ more good sep) (conj eq_refl (conj validity bound))).
    now rewrite (proj2 (Nat.leb_le _ _) room).
Qed.

Print Assumptions back.
Print Assumptions decode.
Print Assumptions length_install.
Print Assumptions parse_ok.
Print Assumptions names.
Print Assumptions gates_ok.
Print Assumptions public.
