(* Audit every theorem of the replacement foundation, including lemmas
   not exported in the progress summaries. Every theorem must be closed;
   its set-theory premise must be in its statement, not a hidden hypothesis.
   This is a proof audit, not a claim that the legacy checker uses this model. *)
let foundation_theorems = [
    "C_EXT", Set_theory_core.C_EXT;
    "C_MEM_PAIR", Set_theory_core.C_MEM_PAIR;
    "C_MEM_UNION", Set_theory_core.C_MEM_UNION;
    "C_MEM_POWER", Set_theory_core.C_MEM_POWER;
    "C_REGULARITY", Set_theory_core.C_REGULARITY;
    "C_MEM_IMAGE", Set_theory_core.C_MEM_IMAGE;
    "C_CHAIN_MEM", Set_theory_core.C_CHAIN_MEM;
    "C_CHAIN_TG", Set_theory_core.C_CHAIN_TG;
    "C_TG_TRANS", Set_theory_core.C_TG_TRANS;
    "C_EMPTY_EXISTS", Set_theory_core.C_EMPTY_EXISTS;
    "C_NOT_MEM_EMPTY", Set_theory_core.C_NOT_MEM_EMPTY;
    "C_NOT_MEM_SELF", Set_theory_core.C_NOT_MEM_SELF;
    "C_NO_TWO_CYCLE", Set_theory_core.C_NO_TWO_CYCLE;
    "C_MEM_SEP", Set_theory_core.C_MEM_SEP;
    "C_IMAGE_CONGR", Set_theory_core.C_IMAGE_CONGR;
    "C_MEM_SING", Set_theory_core.C_MEM_SING;
    "C_SING_INJ", Set_theory_core.C_SING_INJ;
    "C_UNION_SING", Set_theory_core.C_UNION_SING;
    "C_PAIR_EQ_SING", Set_theory_core.C_PAIR_EQ_SING;
    "C_KPAIR_INJ_LEFT", Set_theory_core.C_KPAIR_INJ_LEFT;
    "C_PAIR_INJ_FIXED", Set_theory_core.C_PAIR_INJ_FIXED;
    "C_KPAIR_INJ", Set_theory_core.C_KPAIR_INJ;
    "C_KPAIR_MEM_NONEMPTY", Set_theory_core.C_KPAIR_MEM_NONEMPTY;
    "C_EMPTY_MEM_PTTAG", Set_theory_core.C_EMPTY_MEM_PTTAG;
    "C_PTTAG_NE_SING", Set_theory_core.C_PTTAG_NE_SING;
    "C_PTTAG_NE_KPAIR", Set_theory_core.C_PTTAG_NE_KPAIR;
    "C_MEM_PT", Set_theory_core.C_MEM_PT;
    "C_PT_INHABITED", Set_theory_core.C_PT_INHABITED;
    "C_PT_NE_EMPTY", Set_theory_core.C_PT_NE_EMPTY;
    "C_PT_NE_KPAIR", Set_theory_core.C_PT_NE_KPAIR;
    "C_PT_SUBSINGLETON", Set_theory_core.C_PT_SUBSINGLETON;
    "C_MEM_PROP", Set_theory_core.C_MEM_PROP;
    "C_PT_NOT_MEM_PROP", Set_theory_core.C_PT_NOT_MEM_PROP;
    "C_PROP_NOT_TRANSITIVE", Set_theory_core.C_PROP_NOT_TRANSITIVE;
    "C_MEM_GRAPH", Set_theory_core.C_MEM_GRAPH;
    "C_GRAPH_NE_PT", Set_theory_core.C_GRAPH_NE_PT;
    "C_GRAPH_NOT_MEM_PT", Set_theory_core.C_GRAPH_NOT_MEM_PT;
    "C_GRAPH_CONGR", Set_theory_core.C_GRAPH_CONGR;
    "C_APP_PT", Set_theory_core.C_APP_PT;
    "C_KPAIR_RIGHT_IN_DOUBLE_UNION", Set_theory_core.C_KPAIR_RIGHT_IN_DOUBLE_UNION;
    "C_APP_UNIQUE", Set_theory_core.C_APP_UNIQUE;
    "C_APP_GRAPH", Set_theory_core.C_APP_GRAPH;
    "C_MEM_SIGMA_PAIRS", Set_theory_core.C_MEM_SIGMA_PAIRS;
    "C_SIGMA_PAIRS_CONGR", Set_theory_core.C_SIGMA_PAIRS_CONGR;
    "C_MEM_PISET", Set_theory_core.C_MEM_PISET;
    "C_PISET_CONGR", Set_theory_core.C_PISET_CONGR;
    "C_GRAPH_MEM_PISET", Set_theory_core.C_GRAPH_MEM_PISET;
    "C_NE_PT_OF_MEM_PISET", Set_theory_core.C_NE_PT_OF_MEM_PISET;
    "C_APP_MEM_PISET", Set_theory_core.C_APP_MEM_PISET;
    "C_PISET_PAIR_VALUE", Set_theory_core.C_PISET_PAIR_VALUE;
    "C_APP_PAIR_OF_PISET", Set_theory_core.C_APP_PAIR_OF_PISET;
    "C_GRAPH_APP_EQ", Set_theory_core.C_GRAPH_APP_EQ;
    "C_PISET_DOM_UNIQUE", Set_theory_core.C_PISET_DOM_UNIQUE;
    "C_PISET_EXT", Set_theory_core.C_PISET_EXT;
    "C_TG_SUBSET_MEM", Set_theory_universe.C_TG_SUBSET_MEM;
    "C_TG_POWER_MEM", Set_theory_universe.C_TG_POWER_MEM;
    "C_TG_SEP_MEM", Set_theory_universe.C_TG_SEP_MEM;
    "C_TG_COVERED_MEM", Set_theory_universe.C_TG_COVERED_MEM;
    "C_TG_IMAGE_MEM", Set_theory_universe.C_TG_IMAGE_MEM;
    "C_TG_EMPTY_MEM", Set_theory_universe.C_TG_EMPTY_MEM;
    "C_TG_PAIR_MEM", Set_theory_universe.C_TG_PAIR_MEM;
    "C_TG_UNION_MEM", Set_theory_universe.C_TG_UNION_MEM;
    "C_TG_SING_MEM", Set_theory_universe.C_TG_SING_MEM;
    "C_TG_KPAIR_MEM", Set_theory_universe.C_TG_KPAIR_MEM;
    "C_TG_SIGMA_PAIRS_MEM", Set_theory_universe.C_TG_SIGMA_PAIRS_MEM;
    "C_TG_PISET_MEM", Set_theory_universe.C_TG_PISET_MEM;
    "C_CHAIN_MEM_LT", Set_theory_universe.C_CHAIN_MEM_LT;
    "C_TG_PT_MEM", Set_theory_universe.C_TG_PT_MEM;
    "C_TG_PROP_MEM", Set_theory_universe.C_TG_PROP_MEM;
    "C_TG_POS", Set_theory_universe.C_TG_POS;
    "C_TG_MEM_SUCC", Set_theory_universe.C_TG_MEM_SUCC;
    "C_TG_SUBSET_SUCC", Set_theory_universe.C_TG_SUBSET_SUCC;
    "C_TG_MONO", Set_theory_universe.C_TG_MONO;
    "C_EMPTY_MEM_TG", Set_theory_universe.C_EMPTY_MEM_TG;
    "C_UNIT_MEM_TG", Set_theory_universe.C_UNIT_MEM_TG;
    "C_EMPTY_MEM_PROP", Set_theory_types.C_EMPTY_MEM_PROP;
    "C_UNIT_MEM_PROP", Set_theory_types.C_UNIT_MEM_PROP;
    "C_UNIT_NE_EMPTY", Set_theory_types.C_UNIT_NE_EMPTY;
    "C_NE_PT_OF_TWO", Set_theory_types.C_NE_PT_OF_TWO;
    "C_STRICT_EMPTY", Set_theory_types.C_STRICT_EMPTY;
    "C_STRICT_PROP", Set_theory_types.C_STRICT_PROP;
    "C_IS_TY_NE_PT", Set_theory_types.C_IS_TY_NE_PT;
    "C_STRICT_PISET", Set_theory_types.C_STRICT_PISET;
    "C_TYU_ZERO", Set_theory_types.C_TYU_ZERO;
    "C_MEM_TYU", Set_theory_types.C_MEM_TYU;
    "C_MEM_STRICTU_POS", Set_theory_types.C_MEM_STRICTU_POS;
    "C_STRICTU_SUBSET_TYU", Set_theory_types.C_STRICTU_SUBSET_TYU;
    "C_TYU_MONO", Set_theory_types.C_TYU_MONO;
    "C_PROP_SUBSET_TYU", Set_theory_types.C_PROP_SUBSET_TYU;
    "C_STRICT_TYU", Set_theory_types.C_STRICT_TYU;
    "C_TYU_MEM_TG_SUCC", Set_theory_types.C_TYU_MEM_TG_SUCC;
    "C_TYU_MEM_SUCC", Set_theory_types.C_TYU_MEM_SUCC;
    "C_TYU_NOT_TRANSITIVE", Set_theory_types.C_TYU_NOT_TRANSITIVE;
    "C_PISET_MEM_TYU", Set_theory_types.C_PISET_MEM_TYU;
    "C_MEM_TRUTHVAL", Set_model_ops.C_MEM_TRUTHVAL;
    "C_TRUTHVAL_IN_PROP", Set_model_ops.C_TRUTHVAL_IN_PROP;
    "C_LAMR_MEM", Set_model_ops.C_LAMR_MEM;
    "C_APP_MEM_PIR", Set_model_ops.C_APP_MEM_PIR;
    "C_LAMR_ETA", Set_model_ops.C_LAMR_ETA;
    "C_PROPN_ZERO", Set_model_ops.C_PROPN_ZERO;
    "C_PTN_ZERO", Set_model_ops.C_PTN_ZERO;
    "C_APP_LAMV", Set_model_ops.C_APP_LAMV;
    "C_APP_MEM_PIV", Set_model_ops.C_APP_MEM_PIV;
    "C_REGIME_AGREEMENT", Set_model_ops.C_REGIME_AGREEMENT;
    "C_LAMV_MEM", Set_model_ops.C_LAMV_MEM;
    "C_LAMV_ETA", Set_model_ops.C_LAMV_ETA
];;
let () =
  List.iter (fun (name,th) ->
    if hyp th <> [] then failwith ("Open hypotheses in " ^ name)) foundation_theorems;
  let expected = [ETA_AX; SELECT_AX; INFINITY_AX] in
  if List.length (axioms ()) <> List.length expected ||
     not (List.for_all (fun ax -> List.exists
       (fun trusted -> aconv (concl ax) (concl trusted)) expected) (axioms ()))
  then failwith "Unexpected HOL axiom set";
  Printf.printf "[FOUNDATION AUDIT] %d closed theorems; exactly ETA_AX, SELECT_AX, INFINITY_AX.\n%!"
    (List.length foundation_theorems);;
