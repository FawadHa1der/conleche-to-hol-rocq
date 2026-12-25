(** Recover the chronological list of names and the call graph from
    raw public requests. The domain is supplied by the caller. *)
From Stdlib Require Import List Arith Bool Lia.
From LeanPort Require Import Syntax Checker Declarations.
From Joint Require Import Arrows BottomView PrefixMatchAlias SeedTower ComposeData
  PickTable MotiveDeclHistory.
From Joint Require PickAdmit PickCert PickRead ComposeAdmit ComposeInfer StreamRead StreamReadRequest.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.
Local Unset Lia Cache.

Lemma back ns a w gs :
  rev (inputs ns a (w::gs))=request ns a (length gs) w::rev (inputs ns a gs).
Proof. cbn [inputs]. rewrite rev_app_distr. reflexivity. Qed.

Lemma decode ns a gs rs :
  StreamReadRequest.decode rs=Some (table ns a gs) <-> rs=rev (inputs ns a gs).
Proof.
  split.
  - induction gs as [|w gs ih] in rs|-*;destruct rs as [|r rs];try discriminate;try reflexivity.
    + destruct r;try discriminate. cbn [StreamReadRequest.decode].
      destruct i;try discriminate;destruct (StreamReadRequest.decode rs);discriminate.
    + rewrite back. destruct r;try discriminate. cbn [StreamReadRequest.decode].
      destruct i;try discriminate. destruct (StreamReadRequest.decode rs) eqn:read;[|discriminate].
      intro done. cbn [option_map table node exposed entry] in done.
      injection done. intros. subst. f_equal. now apply ih.
  - intros ->. induction gs as [|w gs ih];[reflexivity|].
    rewrite back. cbn [request exposed submit StreamReadRequest.decode]. now rewrite ih.
Qed.

Fixpoint parse ns a (env:environment) :=
  match env with
  | []=>Some []
  | d::xs=>
    match parse ns a xs,PickRead.row ns a (length xs) d with
    | Some gs,Some w=>if ComposeAdmit.test (length xs) w then Some (w::gs) else None
    | _,_=>None
    end
  end.

Lemma parse_ok ns a env gs : separate ns ->
  (parse ns a env=Some gs <-> env=table ns a gs /\ valid gs /\ Forall (below (length ns)) gs).
Proof.
  intro sep. split.
  - induction env as [|d xs ih] in gs|-*.
    + intro yes. injection yes as <-. repeat constructor.
    + cbn [parse]. destruct (parse ns a xs) as [ys|] eqn:prior;[|discriminate].
      destruct (PickRead.row ns a (length xs) d) as [w|] eqn:read;[|discriminate].
      destruct (ComposeAdmit.test (length xs) w) eqn:ok;[|discriminate].
      intro yes. injection yes as <-. destruct (ih ys eq_refl) as [-> [good small]].
      rewrite length_table in read,ok. apply PickRead.row_iff in read as [-> bound];[|exact sep].
      split;[reflexivity|]. split;[split;[now apply ComposeInfer.inside|assumption]|now constructor].
  - intros [-> [ok small]]. induction small as [|w xs bound _ ih];[reflexivity|].
    cbn [table parse]. rewrite (ih (proj2 ok)),length_table.
    rewrite (proj2 (@PickRead.row_iff ns a (length xs) _ w sep) (conj eq_refl bound)).
    unfold ComposeAdmit.test. now rewrite (proj2 (ComposeInfer.inside _ _) (proj1 ok)).
Qed.

Definition allowed (ns:list name) :=
  PickRead.unique ns && forallb (fun n=>negb (name_mem n reserved_names)) ns.

Lemma guards ns : allowed ns=true <-> separate ns /\ Forall PickAdmit.ordinary ns.
Proof.
  unfold allowed. rewrite andb_true_iff,PickRead.dictionary,forallb_forall,Forall_forall.
  unfold PickAdmit.ordinary. split;intros [unique safe];split;[assumption| |assumption|];
    intros n mem;apply negb_true_iff;now apply safe.
Qed.

Definition inspect a rs :=
  match StreamReadRequest.decode (rev rs) with
  | None=>None
  | Some env=>
    let ns:=rev (map decl_name env) in
    if allowed ns then option_map (pair ns) (parse ns a env) else None
  end.

Theorem recognize a rs ns gs : inspect a rs=Some (ns,gs) <->
  length gs=length ns /\ Forall (below (length ns)) gs /\
  rs=inputs ns a gs /\ separate ns /\ Forall PickAdmit.ordinary ns /\ valid gs.
Proof.
  unfold inspect. split.
  - destruct (StreamReadRequest.decode (rev rs)) as [env|] eqn:data;[|discriminate].
    destruct (allowed _) eqn:ok;[|discriminate]. destruct (parse _ _ env) as [xs|] eqn:read;[|discriminate].
    intro hit. injection hit as same ->. rewrite same in ok,read.
    apply guards in ok as [sep good].
    assert (len:length env=length ns) by (rewrite <-same,length_rev,length_map;reflexivity).
    apply parse_ok in read as [-> [validity small]];try assumption.
    rewrite length_table in len. apply decode in data.
    apply (f_equal (@rev _)) in data. rewrite !rev_involutive in data.
    repeat split;assumption.
  - intros [len [small [-> [sep [free good]]]]].
    rewrite (proj2 (@decode ns a gs (rev (inputs ns a gs))) eq_refl).
    rewrite PickCert.names,len,firstn_all,rev_involutive by lia.
    rewrite (proj2 (guards ns) (conj sep free)).
    rewrite (proj2 (@parse_ok ns a (table ns a gs) gs sep)
      (conj eq_refl (conj good small))). reflexivity.
Qed.

Definition run f a rs :=
  match inspect a rs with
  | Some (ns,gs)=>if ComposeAdmit.limit a gs<=?f then Some (table ns a gs) else None
  | None=>None
  end.

Definition grammar a rs := exists ns gs,
  length gs=length ns /\ Forall (below (length ns)) gs /\ rs=inputs ns a gs.

Theorem public f a rs env : run f a rs=Some env <->
  grammar a rs /\ check_declarations f [] rs=Accept env.
Proof.
  unfold run. split.
  - destruct (inspect a rs) as [[ns gs]|] eqn:ok;[|discriminate].
    destruct (Nat.leb_spec (ComposeAdmit.limit a gs) f);[|discriminate].
    intro yes. injection yes as <-.
    apply recognize in ok as [len [small [-> [sep [free good]]]]].
    split;[now exists ns,gs|]. rewrite (@PickAdmit.public ns a gs f _ len small). auto.
  - intros [(ns & gs & len & small & ->) yes].
    rewrite (@PickAdmit.public ns a gs f _ len small) in yes.
    destruct yes as [sep [free [good [room ->]]]].
    rewrite (proj2 (@recognize a (inputs ns a gs) ns gs) ltac:(repeat split;auto)).
    now rewrite (proj2 (Nat.leb_le _ _) room).
Qed.

Theorem certifies f a rs env : run f a rs=Some env -> certifiable env.
Proof.
  rewrite public. intros [(ns & gs & len & small & ->) ok].
  rewrite (@PickAdmit.bridge ns a gs f _ len small) in ok. tauto.
Qed.

(** The newest body determines the common domain up to erasure of
    leaf labels. The empty input works at any domain. *)
Definition hint rs :=
  match StreamReadRequest.decode (rev rs) with
  | Some []=>Some (leaf 0)
  | Some (d::_)=>
    match decl_value d with Some (ELam _ _ x _)=>StreamRead.domain x | _=>None end
  | None=>None
  end.

Lemma normalized ns a gs : inputs ns (StreamRead.norm a) gs=inputs ns a gs.
Proof.
  induction gs as [|w xs ih];[reflexivity|].
  cbn [inputs]. rewrite ih. unfold request,value,D.
  cbn [paint]. now rewrite StreamRead.erase.
Qed.

Lemma choose rs : (exists a,grammar a rs) -> exists b,hint rs=Some b /\ grammar b rs.
Proof.
  intros (a & ns & gs & len & small & ->).
  unfold hint. rewrite (proj2 (@decode ns a gs (rev (inputs ns a gs))) eq_refl).
  destruct gs as [|w gs].
  - exists (leaf 0). split;[reflexivity|]. now exists ns,[].
  - exists (StreamRead.norm a). split.
    + cbn [table node entry exposed decl_value value]. apply StreamRead.recover.
    + exists ns,(w::gs). rewrite normalized. auto.
Qed.

Definition automatic f rs :=
  match hint rs with Some a=>run f a rs | None=>None end.

Theorem exact f rs env : automatic f rs=Some env <->
  (exists a,grammar a rs) /\ check_declarations f [] rs=Accept env.
Proof.
  unfold automatic. split.
  - destruct (hint rs) as [a|];[|discriminate]. rewrite public.
    intros [form yes]. split;[now exists a|exact yes].
  - intros [form yes]. destruct (choose form) as (a & read & graph).
    rewrite read,public. auto.
Qed.

Theorem certified f rs env : automatic f rs=Some env -> certifiable env.
Proof.
  unfold automatic. destruct (hint rs) as [a|];[|discriminate].
  exact (@certifies f a rs env).
Qed.

Print Assumptions back.
Print Assumptions decode.
Print Assumptions parse_ok.
Print Assumptions guards.
Print Assumptions recognize.
Print Assumptions public.
Print Assumptions certifies.
Print Assumptions normalized.
Print Assumptions choose.
Print Assumptions exact.
Print Assumptions certified.
