(** Source name/level payloads force the real record-application branch.
    Successful complete driver execution yields that actual call's success. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLFrontLineSelectedRun AguaLFrontSourceLineResultPayload
 AguaLFrontSourceLinePayload ScanTypes.
Import ListNotations X64Words AguaL AguaLFrontLineSelectedRun AguaLFrontSourceLineResultPayload
 AguaLFrontSourceLinePayload ScanTypes.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontSourceLineDispatchRun.
Local Opaque word byte U W invoke.
Lemma source_name_tag m i record tag index a b c:
 LineOutputWords m(LRName i record)tag index a b c->0<U tag<=7.
Proof.
 intros[Index Payload];destruct record;cbn[LinePayloadWords]in Payload;
 destruct Payload as[Tag Rest];rewrite Tag;change(U(W 1))with 1||change(U(W 2))with 2;lia.
Qed.
Lemma source_level_tag m i record tag index a b c:
 LineOutputWords m(LRLevel i record)tag index a b c->0<U tag<=7.
Proof.
 intros[Index Payload];destruct record;cbn[LinePayloadWords]in Payload;
 destruct Payload as[Tag Rest];rewrite Tag;
 first[change(0<3<=7)|change(0<4<=7)|change(0<5<=7)|change(0<6<=7)];lia.
Qed.
Theorem front_line_selected_record p k declName recName exprName start values s:
 0<U(nth 1 values(W 0))<=7->
 frontLineSelected p k declName recName exprName start values s=
 invoke p k recName[nth 1 values(W 0);nth 2 values(W 0);nth 3 values(W 0);nth 4 values(W 0);nth 5 values(W 0)]s.
Proof.
 intro Tag;unfold frontLineSelected;rewrite(proj2(Z.eqb_neq (U(nth 1 values(W 0))) 0)ltac:(lia)),(proj2(Z.leb_le (U(nth 1 values(W 0))) 7)ltac:(lia));reflexivity.
Qed.
Theorem front_line_return_success ending action returned final:
 frontLineReturn ending action=Ok(returned,final)->
 returned=[W 1;ending]/\exists values,action=Ok(values,final).
Proof.
 destruct action as[[values after]|error];cbn[frontLineReturn];[|discriminate].
 intro Run;injection Run as Return Final;subst;split;[reflexivity|eauto].
Qed.
End AguaLFrontSourceLineDispatchRun.
Print Assumptions AguaLFrontSourceLineDispatchRun.front_line_selected_record.
