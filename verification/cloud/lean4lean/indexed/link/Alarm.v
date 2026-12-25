(** Binary detection of the earliest native interruption. The summary
    for n is conditional on n being called in isolation on the payload.
    A following call shields all callbacks inside n. In that case only
    the alarm of the suffix matters, and only if n exposes that suffix. *)
From Stdlib Require Import List Arith NArith Bool Lia.
From LeanPort Require Import Syntax Checker Declarations WhnfPolicy.
From Front Require Import HeadScan HeadPath HeadDecide HeadDecision.
From Front Require HeadExact HeadResult.
From Bridge Require Import CostTable.
From Bridge Require Chronology RankPaths Bare.
Import ListNotations.
Set Implicit Arguments.
Local Unset Lia Cache.

Definition marks := list (name * option N).
Fixpoint find (ms:marks) n :=
  match ms with
  | []=>None
  | (i,v)::tail=>if name_eqb n i then v else find tail n
  end.
Definition later (q:cost) (a:option N) :=
  match snd q with []=>option_map (N.add (fst q)) a | _=>None end.
Fixpoint detect ds ms (w:list name) :=
  match w with
  | []=>None
  | n::t=>match t with
    | []=>find ms n
    | _::_=>later (lookup ds n) (detect ds ms t)
    end
  end.

(** The native hook is checked on a successfully rebuilt named
    application. An absent lookup fails before this check. When the
    next instruction is not recognized we leave it to the checker. *)
Definition mark x ds ms n cmd : option N :=
  match cmd with
  | Some Terminal=>if Bare.hook n x then Some 0%N else None
  | Some (Forward u)=>if Bare.hook n x then Some 0%N
                      else option_map N.succ (detect ds ms u)
  | _=>None
  end.
Fixpoint install (x:expr) (env:environment) : rows*marks :=
  match env with
  | []=>([],[])
  | d::e=>let '(ds,ms):=install x e in
    let n:=decl_name d in let cmd:=read [d] n in
    ((n,charge ds n cmd)::ds,(n,mark x ds ms n cmd)::ms)
  end.
Definition cache x env := snd (install x env).
Definition alarm env x w :=
  let '(ds,ms):=install x env in detect ds ms w.

Lemma costs x env : install x env=(table env,cache x env).
Proof.
  induction env as [|d env ih];[reflexivity|].
  unfold cache in *. cbn [install table]. rewrite ih at 1.
  destruct (install x env) as [ds ms]. injection ih as ->. reflexivity.
Qed.

Lemma ext ds ms es ns w :
  (forall n,In n w -> lookup ds n=lookup es n /\ find ms n=find ns n) ->
  detect ds ms w=detect es ns w.
Proof.
  induction w as [|n t ih];intro same;[reflexivity|].
  destruct (same n (or_introl eq_refl)) as [price entry].
  specialize (ih (fun x m=>same x (or_intror m))).
  destruct t as [|j t];[exact entry|].
  change (later (lookup ds n) (detect ds ms (j::t))=later (lookup es n) (detect es ns (j::t))).
  now rewrite price,ih.
Qed.

Lemma drop_mark x d env n :
  Chronology.stamp (d::env) n<S (length env) ->
  find (cache x (d::env)) n=find (cache x env) n.
Proof.
  cbn [Chronology.stamp]. unfold cache at 1. cbn [install]. rewrite costs.
  cbn [snd find]. destruct (name_eqb _ _);[lia|reflexivity].
Qed.
Lemma under_mark x d env n u :
  (forall i,In i u -> Chronology.stamp (d::env) i<Chronology.stamp (d::env) n) ->
  detect (table (d::env)) (cache x (d::env)) u=detect (table env) (cache x env) u.
Proof.
  intro strict. apply ext. intros i m.
  pose proof (Nat.lt_le_trans _ _ _ (strict i m) (Chronology.range (d::env) n)) as lt.
  exact (conj (proj1 (@CostTable.drop d env i lt)) (@drop_mark x d env i lt)).
Qed.

Lemma first_mark x env n :
  (forall u,read env n=Some (Forward u) ->
    forall i,In i u -> Chronology.stamp env i<Chronology.stamp env n) ->
  find (cache x env) n=mark x (table env) (cache x env) n (read env n).
Proof.
  induction env as [|d env ih];intro dec;[reflexivity|].
  unfold cache at 1. cbn [install]. rewrite costs. cbn [snd find].
  destruct (name_eqb n (decl_name d)) eqn:eq.
  - apply name_eqb_eq in eq. subst n.
    assert (same:read [d] (decl_name d)=read (d::env) (decl_name d)).
    { unfold read. cbn [find_decl]. now rewrite name_eqb_refl. }
    rewrite same. destruct (read _ _) as [[| |u]|];try reflexivity.
    unfold mark. now rewrite (@under_mark x d env (decl_name d) u (dec u eq_refl)).
  - assert (same:read (d::env) n=read env n) by
      (unfold read;cbn [find_decl];now rewrite eq).
    assert (keep:Chronology.stamp (d::env) n=Chronology.stamp env n) by
      (cbn [Chronology.stamp];now rewrite eq).
    rewrite same in *.
    assert (prev:forall u,read env n=Some (Forward u) ->
      forall i,In i u -> Chronology.stamp env i<Chronology.stamp env n).
    { intros u get i m. pose proof (dec u get i m) as lt.
      rewrite keep in lt. pose proof (Chronology.range env n).
      rewrite (proj2 (@CostTable.drop d env i ltac:(lia))) in lt. exact lt. }
    rewrite (ih prev). destruct (read _ _) as [[| |u]|];try reflexivity.
    unfold mark. now rewrite (@under_mark x d env n u (dec u eq_refl)).
Qed.

Lemma append ds ms u t : t<>[] ->
  detect ds ms (u++t)=later (plan ds u) (detect ds ms t).
Proof.
  intro nonempty. induction u as [|n u ih].
  - cbn [List.app plan later fst snd]. now destruct (detect ds ms t).
  - cbn [List.app plan]. assert (eq:detect ds ms (n::u++t)=
      later (lookup ds n) (detect ds ms (u++t))) by
        (destruct u,t;first [reflexivity|contradiction]).
    rewrite eq,ih. destruct (lookup ds n) as [a [|i r]];[|reflexivity].
    destruct (plan ds u) as [b [|j s]];[|reflexivity].
    unfold later. cbn [fst snd]. destruct (detect ds ms t);[|reflexivity].
    cbn [option_map]. now rewrite N.add_assoc.
Qed.

Lemma advance env x n t u :
  RankPaths.decreases env (Chronology.stamp env) ->
  read env n=Some (Forward u) ->
  alarm env x (n::t)=
    if Bare.hook n (wrap t x) then Some 0%N else option_map N.succ (alarm env x (u++t)).
Proof.
  intros dec get. unfold alarm. rewrite costs. destruct t as [|j t].
  - rewrite app_nil_r. cbn [detect wrap]. now rewrite (first_mark x env n (dec n)),get.
  - change (later (lookup (table env) n) (detect (table env) (cache x env) (j::t))=
      option_map N.succ (detect (table env) (cache x env) (u++j::t))).
    rewrite (@append _ _ u (j::t) ltac:(discriminate)),(CostTable.first env n (dec n)),get.
    unfold charge,bump,later. cbn [fst snd].
    destruct (snd _);[|reflexivity].
    destruct (detect _ _ _);[|reflexivity]. cbn [option_map]. now rewrite N.add_succ_l.
Qed.

Definition endpoint env r :=
  match HeadResult.stop env r with Some z=>z | None=>Spent end.

(** If expansion exposes its argument or reaches an unsupported
    instruction, report only native failures *before* that endpoint. *)
Theorem path_alarm env x w ds r :
  RankPaths.decreases env (Chronology.stamp env) -> path env w ds r -> final env r ->
  alarm env x w=option_map N.of_nat (Bare.trip env x w ds (endpoint env r)).
Proof.
  intros dec route. induction route as [w|n t u ds r get sub ih];intro last.
  - destruct w as [|n t];unfold alarm;rewrite costs;[reflexivity|].
    unfold endpoint. cbn [HeadResult.stop Bare.trip final] in *.
    destruct t as [|j t].
    + cbn [detect].
      rewrite (first_mark x env n (dec n)).
      destruct (read env n) as [[| |u]|];try reflexivity;[|contradiction].
      cbn [mark wrap]. now destruct (Bare.hook n x).
    + cbn [detect].
      rewrite (CostTable.first env n (dec n)).
      destruct (read env n) as [[| |u]|];try reflexivity;contradiction.
  - rewrite (@advance env x n t u dec get),(ih last).
    cbn [Bare.trip tl]. rewrite get. destruct (Bare.hook _ _);[reflexivity|].
    destruct (Bare.trip _ _ _ _ _);[|reflexivity]. cbn [option_map].
    now rewrite Nat2N.inj_succ.
Qed.

Theorem exact env x w ds r :
  Chronology.ordered env -> decide env w=Some (ds,r) ->
  alarm env x w=option_map N.of_nat (Bare.trip env x w ds (endpoint env r)).
Proof.
  intros ord hit. apply finite_iff in hit as [route last].
  exact (@path_alarm env x w ds r (decreases ord) route last).
Qed.

Definition due (i:N) := if N.eqb i 0 then 2 else 3.
Definition answer env x fuel (d:N) z (a:option N) : result expr :=
  let k:=match a with Some j=>j | None=>d end in
  match fuel with
  | 0=>Decline OutOfFuel
  | S _=>if core_supported env x then
      if N.ltb k (N.of_nat normal_whnf_rounds) && (due k<=?fuel)
      then match a with
        | Some _=>Decline UnsupportedExpression
        | None=>HeadExact.answer x z
        end
      else Decline OutOfFuel
    else Decline UnsupportedExpression
  end.

Lemma binary env x fuel ds z a :
  answer env x fuel (N.of_nat (length ds)) z (option_map N.of_nat a)=
  Bare.response fuel env x ds z a.
Proof.
  assert (lt:forall i,N.ltb (N.of_nat i) (N.of_nat normal_whnf_rounds)=
      (i<?normal_whnf_rounds)).
  { intro i. apply Bool.eq_true_iff_eq. rewrite N.ltb_lt,Nat.ltb_lt. generalize normal_whnf_rounds. intros. lia. }
  assert (fee:forall i,due (N.of_nat i)=Bare.fee i) by (destruct i;reflexivity).
  destruct fuel;[reflexivity|]. destruct a;unfold answer,Bare.response;
    cbn [option_map Bare.delay];now rewrite lt,fee.
Qed.

(** None means that the endpoint lies outside this response test.
    A missing lookup is conclusive and is never a native terminal. *)
Definition observe env x w fuel : option (result expr) :=
  let '(ds,ms):=install x env in
  let '(d,r):=plan ds w in
  match HeadResult.stop env r with
  | Some z=>Some (answer env x fuel d z (detect ds ms w))
  | None=>None
  end.

Theorem observe_ok env w x fuel ps g : Chronology.ordered env ->
  observe env x w fuel=
    match HeadResult.stop env (snd (plan (table env) w)) with
    | Some _=>Some (whnf fuel env ps g (wrap w x))
    | None=>None end.
Proof.
  intro ord. destruct (@realize env w ord) as (ds & r & hit & cost).
  pose proof (@exact env x w ds r ord hit) as alarm_eq.
  unfold observe. unfold alarm in alarm_eq. rewrite costs in alarm_eq.
  rewrite costs,cost,alarm_eq. cbn [snd].
  unfold endpoint. destruct (HeadResult.stop env r) as [z|] eqn:stop;[|reflexivity].
  apply finite_iff in hit as [route _].
  rewrite binary. now rewrite (@Bare.path_result env w ds r z route stop).
Qed.
Theorem public f rs env w x fuel ps g : check_declarations f [] rs=Accept env ->
  observe env x w fuel=
    match HeadResult.stop env (snd (plan (table env) w)) with
    | Some _=>Some (whnf fuel env ps g (wrap w x))
    | None=>None end.
Proof.
  intro ok. apply observe_ok. exact (@Chronology.chronological f rs env ok).
Qed.

Module Control.
Definition n:=core_reduce_nat_name.
Definition arg:=EConst (Test.key 201) [].
Definition terminal:=Build_declaration n [] Test.T None DAssumption HintOpaque.
Definition graph:=terminal::Test.graph 64.
Definition query:=[Test.key 64;n].
Definition outside:=Build_declaration n [] Test.T None DOpaque HintOpaque.
Definition linked:=Build_declaration n [] Test.T (Some (Test.body [Test.key 64;Test.key 65]))
  DDefinition HintOpaque.
End Control.

Example accepted :
  check_declarations 3 []
    (Test.batch 64++[InputAxiom Control.n [] Test.T false])=Accept Control.graph.
Proof. vm_compute. reflexivity. Qed.
Example huge :
  alarm Control.graph Control.arg Control.query=Some 36893488147419103231%N /\
  observe Control.graph Control.arg Control.query 3=Some (Decline OutOfFuel) /\
  alarm Control.graph Control.arg (Control.query++[Test.key 0])=None.
Proof. vm_compute. repeat split. Qed.

Example early :
  let e:=Control.linked::Test.env in
  alarm e Control.arg [Control.n]=Some 0%N /\
  observe e Control.arg [Control.n] 2=Some (Decline UnsupportedExpression) /\
  alarm e Control.arg [Control.n;Control.n]=None /\
  observe e Control.arg [Control.n;Control.n] 3=Some (Decline OutOfFuel).
Proof. vm_compute. repeat split. Qed.

Example boundary :
  alarm [] Control.arg [Control.n]=None /\
  observe [] Control.arg [Control.n] 2=Some (Reject UnknownConstant) /\
  alarm [Control.outside] Control.arg [Control.n]=None /\
  observe [Control.outside] Control.arg [Control.n] 2=None /\
  observe [] Control.arg [] 2=None.
Proof. vm_compute. repeat split. Qed.

Print Assumptions costs.
Print Assumptions ext.
Print Assumptions drop_mark.
Print Assumptions under_mark.
Print Assumptions first_mark.
Print Assumptions append.
Print Assumptions advance.
Print Assumptions path_alarm.
Print Assumptions exact.
Print Assumptions binary.
Print Assumptions observe_ok.
Print Assumptions public.
Print Assumptions accepted.
Print Assumptions huge.
Print Assumptions early.
Print Assumptions boundary.
