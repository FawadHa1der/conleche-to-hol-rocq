(** The actual string terminator executes at an input-sized finite fuel.
    The theorem constructs the invocation rather than assuming its result. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLFrontMatchSafe AguaLFrontStrCloseCode
 AguaLFrontStrCloseExecution AguaLFrontStrCloseComplete AguaLFrontStrCloseValue.
Import ListNotations X64Words AguaL AguaLFrontMatchSafe AguaLFrontStrCloseCode
 AguaLFrontStrCloseExecution AguaLFrontStrCloseComplete AguaLFrontStrCloseValue.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontStrCloseInvocation.
Local Opaque word byte U W len8 strCloseModel.
Theorem str_close_exists p fuel classes name s index :
 lookup p name=Some(exactStrClose classes) ->
 (Z.to_nat(U(len8(heap s)243)-U index)<fuel)%nat ->
 exists values final,invoke p(exec p fuel)name[index]s=Ok(values,final).
Proof.
 intros Name Enough;destruct fuel as[|fuel];[lia|].
 destruct(str_close_body_exists p classes fuel(State(heap s)(localsInit[index]))Enough)as[q[t Body]].
 unfold invoke;rewrite Name.
 change(exists values final,bind(step p(exec p fuel)(strCloseBody classes)(State(heap s)(localsInit[index])))
  (fun result=>let '(signal,last):=result in Ok(retVal signal,State(heap last)(locals s)))=Ok(values,final)).
 rewrite Body;cbn[bind];eauto.
Qed.
Lemma str_close_budget m index :
 (Z.to_nat(U(len8 m 243)-U index)<Datatypes.S(List.length(bytes m 243)))%nat.
Proof.
 pose proof(len8_no_larger m 243);pose proof(U_range index).
 destruct(Z_le_gt_dec(U(len8 m 243)-U index)0)as[Nonpositive|Positive].
 - destruct(U(len8 m 243)-U index);cbn;lia.
 - assert(Z.of_nat(Z.to_nat(U(len8 m 243)-U index))=U(len8 m 243)-U index)
   by(rewrite Z2Nat.id;lia);lia.
Qed.
Theorem str_close_value_model p classes name s index :
 lookup p name=Some(exactStrClose classes) ->
 strCloseModel(Datatypes.S(List.length(bytes(heap s)243)))(heap s)classes index=
 Some(strCloseValue(heap s)classes index).
Proof.
 intro Name;destruct(str_close_exists p(Datatypes.S(List.length(bytes(heap s)243)))classes name s index
  Name(str_close_budget(heap s)index))as[values[final Run]].
 destruct(str_close_invoke p(Datatypes.S(List.length(bytes(heap s)243)))classes name s index values final Name Run)
 as[value[Values[Final Model]]].
 unfold strCloseValue;rewrite Model;reflexivity.
Qed.
Theorem str_close_complete p fuel classes name s index :
 lookup p name=Some(exactStrClose classes) ->
 (Z.to_nat(U(len8(heap s)243)-U index)<fuel)%nat ->
 invoke p(exec p fuel)name[index]s=Ok([strCloseValue(heap s)classes index],s).
Proof.
 intros Name Enough;destruct(str_close_exists p fuel classes name s index Name Enough)as[values[final Run]].
 destruct(str_close_invoke p fuel classes name s index values final Name Run)as[value[Values[Final Model]]].
 pose proof(str_close_value_model p classes name s index Name)as Canonical.
 pose proof(str_close_model_unique fuel(Datatypes.S(List.length(bytes(heap s)243)))(heap s)classes index
  value(strCloseValue(heap s)classes index)Model Canonical)as Value;subst;exact Run.
Qed.
Theorem str_close_finite p classes name s index :
 lookup p name=Some(exactStrClose classes) ->
 invoke p(exec p(Datatypes.S(List.length(bytes(heap s)243))))name[index]s=
 Ok([strCloseValue(heap s)classes index],s).
Proof. intro Name;apply str_close_complete;[exact Name|apply str_close_budget]. Qed.
End AguaLFrontStrCloseInvocation.
Print Assumptions AguaLFrontStrCloseInvocation.str_close_finite.
