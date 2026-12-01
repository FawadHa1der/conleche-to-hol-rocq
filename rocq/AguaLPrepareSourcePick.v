(** Source first-match selection on the exact unused subsequence.  The
    indices stay attached until the physical used-vector update is applied. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat.
From ConLeche Require Import Syntax SourcePrepareFront.
Import ListNotations.
Unset Implicit Arguments.
Module AguaLPrepareSourcePick.
Definition row := (nat*Declaration)%type.
Definition unusedRows (used:nat->bool)(rows:list row):=filter(fun item=>negb(used(fst item)))rows.
Fixpoint pickRow name(rows:list row):option row*list row:=match rows with
 |[] =>(None,[])
 |item::rest=>if SourcePrepareFront.declares name(snd item)then(Some item,rest)else
    let '(chosen,remaining):=pickRow name rest in(chosen,item::remaining)
 end.
Theorem pick_row_source name rows:
 SourcePrepareFront.pick name(map snd rows)=
 (option_map snd(fst(pickRow name rows)),map snd(snd(pickRow name rows))).
Proof.
 induction rows as[|[index declaration]rest IH];[reflexivity|].
 cbn[map pickRow SourcePrepareFront.pick snd];destruct(SourcePrepareFront.declares name declaration);[reflexivity|].
 rewrite IH;destruct(pickRow name rest)as[chosen remaining];reflexivity.
Qed.
Theorem pick_row_none name rows:
 Forall(fun item=>SourcePrepareFront.declares name(snd item)=false)rows->pickRow name rows=(None,rows).
Proof.
 intro Absent;induction Absent as[|item rest Head Tail IH];[reflexivity|].
 cbn[pickRow];rewrite Head,IH;reflexivity.
Qed.
Theorem pick_row_first name before chosen after:
 Forall(fun item=>SourcePrepareFront.declares name(snd item)=false)before->
 SourcePrepareFront.declares name(snd chosen)=true->
 pickRow name(before++chosen::after)=(Some chosen,before++after).
Proof.
 intros Absent Match;induction Absent as[|item rest Head Tail IH];cbn[app pickRow];[rewrite Match|rewrite Head,IH];reflexivity.
Qed.
Theorem unused_rows_mark before chosen after used:
 used(fst chosen)=false->
 Forall(fun item=>fst item<>fst chosen)(before++after)->
 unusedRows(fun index=>Nat.eqb index(fst chosen)||used index)(before++chosen::after)=unusedRows used(before++after).
Proof.
 intros Unused Unique;apply Forall_app in Unique;destruct Unique as[Left Right].
 unfold unusedRows;rewrite !filter_app;cbn[filter];rewrite Nat.eqb_refl;cbn[orb negb].
 f_equal.
 - clear Right;induction Left as[|item rest Different Tail IH];[reflexivity|].
   cbn[filter];rewrite(proj2(Nat.eqb_neq _ _)Different);cbn[orb];rewrite IH;reflexivity.
 - clear Left;induction Right as[|item rest Different Tail IH];[reflexivity|].
   cbn[filter];rewrite(proj2(Nat.eqb_neq _ _)Different);cbn[orb];rewrite IH;reflexivity.
Qed.
Theorem unused_rows_first name before chosen after used:
 used(fst chosen)=false->
 Forall(fun item=>used(fst item)=false->SourcePrepareFront.declares name(snd item)=false)before->
 SourcePrepareFront.declares name(snd chosen)=true->
 pickRow name(unusedRows used(before++chosen::after))=
 (Some chosen,unusedRows used(before++after)).
Proof.
 intros Unused Earlier Match;unfold unusedRows;rewrite !filter_app;cbn[filter];rewrite Unused;cbn[negb].
 apply pick_row_first;[|exact Match].
 apply Forall_forall;intros item Member;apply filter_In in Member;destruct Member as[Member Keep].
 apply(proj1(Forall_forall _ _)Earlier item Member);apply negb_true_iff in Keep;exact Keep.
Qed.
End AguaLPrepareSourcePick.
Print Assumptions AguaLPrepareSourcePick.unused_rows_first.
Print Assumptions AguaLPrepareSourcePick.unused_rows_mark.
