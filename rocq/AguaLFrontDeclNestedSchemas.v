(** Exact endpoint-reader names of mutual recursor and inductive-block
    declarations. They compose the actual four object-list validators. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import AguaLFrontDeclCode AguaLFrontDeclSchemas AguaLFrontDeclEndpoints.
Import ListNotations AguaLFrontDeclCode AguaLFrontDeclSchemas AguaLFrontDeclEndpoints.
Open Scope string_scope.
Open Scope Z_scope.
Module AguaLFrontDeclNestedSchemas.
Definition ruleListNames:=["scan_rules"].
Definition inductiveListNames:=["scan_ind_ctors";"scan_ind_recs";"scan_ind_types"].
Theorem recursor_endpoints:EndpointFields indRecFields ruleListNames.
Proof.
 intros f Member;cbn[indRecFields In]in Member;repeat destruct Member as[<-|Member];
 cbn[declReader boolean naturals slot endpoint];auto;try contradiction;
 (right;right;right;eexists;split;[reflexivity|cbn[ruleListNames In];auto]).
Qed.
Theorem inductive_endpoints:EndpointFields indDeclFields inductiveListNames.
Proof.
 intros f Member;cbn[indDeclFields In]in Member;repeat destruct Member as[<-|Member];
 cbn[declReader boolean naturals slot endpoint];auto;try contradiction;
 (right;right;right;eexists;split;[reflexivity|cbn[inductiveListNames In];auto]).
Qed.
End AguaLFrontDeclNestedSchemas.
Print Assumptions AguaLFrontDeclNestedSchemas.inductive_endpoints.
