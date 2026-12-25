(** Keep only a potential interruption on a bare argument at the
    bottom of the forwarding stack. Each earlier call contributes
    one round and a local depth charge. The interrupted call does
    not pay for the metadata in its unused body. The residual is
    evaluated separately and never supplies the alarm here. *)
From Stdlib Require Import List Arith NArith Bool Lia.
From LeanPort Require Import Syntax.
From Front Require Import HeadScan HeadPath HeadDecide HeadDecision.
From Bridge Require Chronology RankPaths Bare CostTable.
From Peel Require Import Path.
From Peel Require Strip Charge.
Import ListNotations.
Set Implicit Arguments.
Local Unset Lia Cache.

Definition signal := (N * nat)%type.
Definition marks := list (name * option signal).
Fixpoint find (ms:marks) n :=
  match ms with
  | []=>None
  | (i,v)::tail=>if name_eqb n i then v else find tail n
  end.
Definition later (q:cost) (a:option signal) :=
  match q with
  | (k,[],h,_,_)=>if N.eqb k 0 then a else
      option_map (fun z=>((k+fst z)%N,Nat.max h (snd z))) a
  | _=>None end.
Fixpoint detect ds ms (w:list name) :=
  match w with
  | []=>None
  | n::t=>match t with
    | []=>find ms n
    | _::_=>later (lookup ds n) (detect ds ms t)
    end
  end.

Definition ahead h (z:signal) := (N.succ (fst z),Nat.max (h+2) (snd z)).
Definition mark x ds ms n h cmd :=
  match cmd with
  | Some (Forward u)=>if Bare.hook n x then Some (0%N,0)
      else option_map (ahead h) (detect ds ms u)
  | _=>None
  end.

Section Table.
Variable fee:name->nat.

Fixpoint install (x:expr) (env:environment) : rows*marks :=
  match env with
  | []=>([],[])
  | d::e=>let '(ds,ms):=install x e in
    let n:=decl_name d in let cmd:=read [d] n in
    ((n,charge ds n (fee n) cmd)::ds,(n,mark x ds ms n (fee n) cmd)::ms)
  end.
Definition cache x env := snd (install x env).

Lemma costs x env : install x env=(compile fee env,cache x env).
Proof.
  induction env as [|d env ih];[reflexivity|].
  unfold cache in *. cbn [install compile]. rewrite ih at 1.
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
  detect (compile fee (d::env)) (cache x (d::env)) u=
    detect (compile fee env) (cache x env) u.
Proof.
  intro strict. apply ext. intros i m.
  pose proof (Nat.lt_le_trans _ _ _ (strict i m) (Chronology.range (d::env) n)) as lt.
  exact (conj (proj1 (@Path.drop fee d env i lt)) (@drop_mark x d env i lt)).
Qed.

Lemma first_mark x env n :
  (forall u,read env n=Some (Forward u) ->
    forall i,In i u -> Chronology.stamp env i<Chronology.stamp env n) ->
  find (cache x env) n=mark x (compile fee env) (cache x env) n (fee n) (read env n).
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
      rewrite (proj2 (@Path.drop fee d env i ltac:(lia))) in lt. exact lt. }
    rewrite (ih prev). destruct (read _ _) as [[| |u]|];try reflexivity.
    unfold mark. now rewrite (@under_mark x d env n u (dec u eq_refl)).
Qed.
End Table.

Definition alarm env x w :=
  let '(ds,ms):=install (Strip.depth env) x (Strip.erase env) in detect ds ms w.

Lemma compose a b t y :
  later a (later b y)=later (more a t b) y.
Proof.
  destruct a as [[[[k [|n r]] x] p] h];[|reflexivity].
  destruct b as [[[[j u] z] q] g].
  destruct k,j,u,y as [v|];try reflexivity.
  cbn [more add later option_map fst snd N.eqb]. now rewrite N.add_assoc,Nat.max_assoc.
Qed.

Lemma append ds ms u t : t<>[] ->
  detect ds ms (u++t)=later (plan ds u) (detect ds ms t).
Proof.
  intro nonempty. induction u as [|n u ih].
  - reflexivity.
  - cbn [List.app plan]. assert (eq:detect ds ms (n::u++t)=
      later (lookup ds n) (detect ds ms (u++t))) by
        (destruct u,t;first [reflexivity|contradiction]).
    rewrite eq,ih. apply compose.
Qed.

Lemma once h q a :
  later (add (one h) q) a=option_map (ahead h) (later q a).
Proof.
  destruct q as [[[[j u] z] p] g].
  change (add (one h) (j,u,z,p,g)) with (more (one h) [] (j,u,z,p,g)).
  rewrite <-compose. unfold later at 1. cbn [one N.eqb].
  destruct (later _ _);[|reflexivity]. cbn [option_map ahead]. now rewrite N.add_1_l.
Qed.

Lemma advance env x n t u :
  RankPaths.decreases (Strip.erase env) (Chronology.stamp (Strip.erase env)) ->
  read (Strip.erase env) n=Some (Forward u) ->
  alarm env x (n::t)=
    if Bare.hook n (wrap t x) then Some (0%N,0)
    else option_map (ahead (Strip.depth env n)) (alarm env x (u++t)).
Proof.
  intros dec get. unfold alarm. rewrite costs. destruct t as [|j t].
  - rewrite app_nil_r. cbn [detect wrap]. now rewrite (first_mark _ x _ n (dec n)),get.
  - change (later (lookup (table env) n)
      (detect (table env) (cache (Strip.depth env) x (Strip.erase env)) (j::t))=
      option_map (ahead (Strip.depth env n))
        (detect (table env) (cache (Strip.depth env) x (Strip.erase env)) (u++j::t))).
    unfold table. rewrite (@append _ _ u (j::t) ltac:(discriminate)),
      (Path.first _ _ n (dec n)),get. apply once.
Qed.

Theorem path_alarm env x w ds r :
  RankPaths.decreases (Strip.erase env) (Chronology.stamp (Strip.erase env)) ->
  path (Strip.erase env) w ds r -> final (Strip.erase env) r ->
  alarm env x w=option_map (fun i=>(N.of_nat i,Charge.high env (firstn i ds)))
    (Bare.trip (Strip.erase env) x w ds Spent).
Proof.
  intros dec route. induction route as [w|n t u ds r get sub ih];intro done.
  - destruct w as [|n t];unfold alarm;rewrite costs;[reflexivity|].
    cbn [Bare.trip final] in *. destruct t as [|j t].
    + cbn [detect]. rewrite (first_mark _ x _ n (dec n)).
      destruct (read _ n) as [[| |u]|];try reflexivity;contradiction.
    + cbn [detect]. rewrite (Path.first _ _ n (dec n)).
      destruct (read _ n) as [[| |u]|];try reflexivity;contradiction.
  - rewrite (@advance env x n t u dec get),(ih done).
    cbn [Bare.trip tl]. rewrite get. destruct (Bare.hook _ _);[reflexivity|].
    destruct (Bare.trip _ _ _ _ _);[|reflexivity].
    cbn [option_map ahead fst snd firstn Charge.high]. now rewrite Nat2N.inj_succ.
Qed.

Theorem exact env x w ds r :
  Chronology.ordered (Strip.erase env) -> decide (Strip.erase env) w=Some (ds,r) ->
  alarm env x w=option_map (fun i=>(N.of_nat i,Charge.high env (firstn i ds)))
    (Bare.trip (Strip.erase env) x w ds Spent).
Proof.
  intros ord hit. apply finite_iff in hit as [route done].
  exact (@path_alarm env x w ds r (CostTable.decreases ord) route done).
Qed.

Print Assumptions costs.
Print Assumptions ext.
Print Assumptions drop_mark.
Print Assumptions under_mark.
Print Assumptions first_mark.
Print Assumptions compose.
Print Assumptions append.
Print Assumptions once.
Print Assumptions advance.
Print Assumptions path_alarm.
Print Assumptions exact.
