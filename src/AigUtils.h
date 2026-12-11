#ifndef _AIGUTILS_H_
#define _AIGUTILS_H_

#include "avy/AvyAbc.h"

#include "aig/aig/aig.h"
#include "aig/gia/gia.h"
#include "avy/Util/AvyTribool.h"
#include "AvyTypes.h" //IntVector

#include <memory>
#include <ostream>
#include <string>
#include <vector>

namespace avy {
using namespace avy::abc;

namespace {
struct aig_deleter {
  void operator()(Aig_Man_t *p) {
    if (p)
      Aig_ManStop(p);
  }
};
} // namespace

inline AigManPtr aigPtr(Aig_Man_t *p) { return AigManPtr(p, aig_deleter()); }

inline AigManPtr newAigPtr(int nNodesMax) {
  return aigPtr(Aig_ManStart(nNodesMax));
}

/// Inputs and latch resets of an AIGER file, as needed to write a witness
struct AigFileInfo {
  int nPis;
  /// reset of each latch: 0, 1 or 2 when the latch starts at either value
  std::vector<int> vInit;
  AigFileInfo() : nPis(-1) {}
};

/**
 * Read an AIGER file as a single safety property: the plain outputs are
 * dropped when the file has bad-state properties (AIGER 1.9), a latch that
 * may start at either value gets a free input for its first value,
 * invariant constraints are folded into the property, and only the first
 * property is kept.
 */
Aig_Man_t *Aig_LoadSafetyAig(const std::string &fname, AigFileInfo &info);

/**
 * Write an AIGER witness for the file described by info. Each entry of
 * frames holds the input values of one step of the loaded model: the
 * inputs of the file, then one input per latch that may start at either
 * value.
 */
void Aig_PrintWitness(std::ostream &out, const AigFileInfo &info,
                      const std::vector<std::string> &frames);

Aig_Man_t *Aig_ManReplacePo(Aig_Man_t *pSeqMan, Aig_Man_t *pCombMan,
                            bool fComp);
/**
 * Duplicate an AIG but
 * keep only single po nPo
 * or no po if nPo is -1
 * remove registers unless fKeepRegs is true
 */
Aig_Man_t *Aig_ManDupSinglePo(Aig_Man_t *p, int nPo, bool fKeepRegs = true);

inline Aig_Man_t *Aig_ManDupNoPo(Aig_Man_t *p) {
  return Aig_ManDupSinglePo(p, -1, true);
}

/**
 * Duplicate an Aig via Gia
 */
Aig_Man_t *Aig_ManGiaDup(Aig_Man_t *pAig);

/**
 * Rebuild an Aig via Gia and deallocate the old one
 */
Aig_Man_t *Aig_ManRebuild(Aig_Man_t **ppAig);
void Aig_ManRebuild(Aig_Man_t *pAig, AigManPtr &res);

bool Aig_ObjDbgCompare(Aig_Obj_t *pObj1, Aig_Obj_t *pObj2);
/**
 * Structurally compare two Aig for debugging
 */
bool Aig_ManDbgCompare(Aig_Man_t *pAig1, Aig_Man_t *pAig2);

/**
 * Generic simplification
 */
Aig_Man_t *Aig_ManSimplifyComb(Aig_Man_t *p);

/**
 * Insert a reset PI, called r.
 * When r is true, the registers are reset to 0
 */
Aig_Man_t *Aig_AddResetPi(Aig_Man_t *p);

/**
 * Insert a stuttering Pi called r.
 * When r is true, the registers do not change
 */
Aig_Man_t *Aig_AddStutterPi(Aig_Man_t *p);

/**
 * Duplicate and stutter the unique first Po
 * stick-on-error
 */
Aig_Man_t *Aig_AddStutterPo(Aig_Man_t *p);

/**
 * Create an AIG with PO = AND (!PI_0, ..., !PI_N)
 */
Aig_Man_t *Aig_CreateAllZero(unsigned nPiNum);


Aig_Man_t *Aig_DupWithCiVals(Aig_Man_t *p, const std::vector<tribool> &vals);

Gia_Man_t *Gia_DupWithCiVals(Gia_Man_t *p, const std::vector<tribool> &vals);

Gia_Man_t *Gia_DupWithCiEquivs(Gia_Man_t *p, const IntVector &equiv);

Aig_Man_t *Aig_DupWithCiEquivs(Aig_Man_t *p, const IntVector &equiv);

Aig_Man_t *Aig_SatSweep(Aig_Man_t *p, IntVector &equivClasses);
Aig_Man_t *Aig_SatSweep(Aig_Man_t *p);

/**
   Returns the support of a list of Po of an AIG
   A support is the set of all Pi that derive the Pos.
   In other words, the Po are a function of the support.
 */
void Aig_GetSupport(Aig_Man_t *pAig,
                    const IntVector &pos,
                    IntVector &support);
} // namespace avy

#endif /* _AIGUTILS_H_ */
