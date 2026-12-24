/*
 *  Copyright (c) 2018-2022, Martin Blicha <martin.blicha@gmail.com>
 *
 *  SPDX-License-Identifier: MIT
 */

#include "Tableau.h"

#include <iostream>

#ifdef SIMPLEX_DEBUG
#define simplex_assert(x) assert(x)
#else
#define simplex_assert(x)
#endif // SIMPLEX_DEBUG

namespace opensmt {
namespace {
    template<class C, class E>
    inline bool contains(C const & container, E const & elem) {
        return container.find(elem) != container.end();
    }
} // namespace

Tableau::Row::Row(Polynomial const & poly) {
    FastRational commonDen = 1;
    for (auto const & term : poly) {
        if (not term.coeff.isInteger()) { commonDen = lcm(commonDen, term.coeff.get_den()); }
    }
    terms.reserve(poly.size());
    for (auto const & term : poly) {
        assert(not term.coeff.isZero());
        terms.push_back({term.var, FastInteger::fromRational(commonDen.isOne() ? term.coeff : term.coeff * commonDen)});
    }
    den = FastInteger::fromRational(commonDen);
    assert(isWellFormed());
}

Real Tableau::Row::getCoeff(Term const & term) const {
    if (den.isOne()) { return term.coeff.toRational(); }
    return term.coeff.toRational() / den.toRational();
}

Real Tableau::Row::getCoeff(LVRef var) const {
    auto it = findTermForVar(var);
    assert(it != terms.end());
    return getCoeff(*it);
}

Tableau::Row::terms_t::const_iterator Tableau::Row::findTermForVar(LVRef var) const {
    auto it = std::lower_bound(terms.begin(), terms.end(), var,
                               [](Term const & term, LVRef v) { return term.var.x < v.x; });
    return it != terms.end() and it->var == var ? it : terms.end();
}

Tableau::Row::terms_t::iterator Tableau::Row::findTermForVar(LVRef var) {
    auto it = std::lower_bound(terms.begin(), terms.end(), var,
                               [](Term const & term, LVRef v) { return term.var.x < v.x; });
    return it != terms.end() and it->var == var ? it : terms.end();
}

FastInteger Tableau::Row::removeVar(LVRef var) {
    auto it = findTermForVar(var);
    assert(it != terms.end());
    FastInteger coeff = std::move(it->coeff);
    terms.erase(it);
    return coeff;
}

void Tableau::Row::reduce() {
    if (den.isOne()) { return; }
    FastInteger divisor = den;
    for (auto const & term : terms) {
        divisor = gcd(divisor, term.coeff);
        if (divisor.isOne()) { return; }
    }
    for (auto & term : terms) {
        term.coeff.divExact(divisor);
    }
    den.divExact(divisor);
}

bool Tableau::Row::isWellFormed() const {
    if (not isPositive(den)) { return false; }
    FastInteger divisor = den;
    for (auto it = terms.begin(); it != terms.end(); ++it) {
        if (it->coeff.isZero()) { return false; }
        if (it != terms.begin() and not(std::prev(it)->var.x < it->var.x)) { return false; }
        divisor = gcd(divisor, it->coeff);
    }
    return divisor.isOne();
}

void Tableau::nonbasicVar(LVRef v) {
    if (isProcessed(v)) { return; }
    newNonbasicVar(v);
}

void Tableau::newNonbasicVar(LVRef v) {
    assert(!isProcessed(v));
    ensureTableauReadyFor(v);
    assert(!cols[v.x]);
    cols[v.x] = std::make_unique<Column>();
    varTypes[getVarId(v)] = VarType::NONBASIC;
}

void Tableau::newRow(LVRef v, std::unique_ptr<Polynomial> poly) {
    assert(!isProcessed(v));
    ensureTableauReadyFor(v);
    addRow(v, std::make_unique<Row>(*poly));
    varTypes[getVarId(v)] = VarType::QUASIBASIC;
    normalizeRow(v);
}

std::size_t Tableau::getNumOfCols() const {
    return cols.size();
}

std::size_t Tableau::getPolySize(LVRef basicVar) const {
    assert(rows[basicVar.x]);
    return rows[basicVar.x]->size();
}

Real Tableau::getCoeff(LVRef basicVar, LVRef nonBasicVar) const {
    assert(rows[basicVar.x]);
    return rows[basicVar.x]->getCoeff(nonBasicVar);
}

Tableau::column_t const & Tableau::getColumn(LVRef nonBasicVar) const {
    assert(cols[nonBasicVar.x]);
    return *cols[nonBasicVar.x];
}

Tableau::Row const & Tableau::getRow(LVRef basicVar) const {
    assert(rows[basicVar.x]);
    return *rows[basicVar.x];
}

Tableau::Row & Tableau::getMutableRow(LVRef basicVar) {
    assert(rows[basicVar.x]);
    return *rows[basicVar.x];
}

Tableau::rows_t const & Tableau::getRows() const {
    return rows;
}

std::vector<LVRef> Tableau::getNonBasicVars() const {
    std::vector<LVRef> res;
    res.resize(varTypes.size());
    for (unsigned i = 0; i < varTypes.size(); ++i) {
        if (varTypes[i] == VarType::NONBASIC) { res.push_back(LVRef{i}); }
    }
    return res;
}

void Tableau::addRow(LVRef v, std::unique_ptr<Row> row) {
    assert(!rows[v.x]);
    rows[v.x] = std::move(row);
}

std::unique_ptr<Tableau::Row> Tableau::removeRow(LVRef v) {
    assert(rows[v.x]);
    std::unique_ptr<Row> res;
    assert(!res);
    res.swap(rows[v.x]);
    return res;
}

void Tableau::moveRowFromTo(LVRef from, LVRef to) {
    assert(!rows[to.x]);
    assert(rows[from.x]);
    rows[to.x] = std::move(rows[from.x]);
}

void Tableau::moveColFromTo(LVRef from, LVRef to) {
    assert(!cols[to.x]);
    assert(cols[from.x]);
    cols[to.x] = std::move(cols[from.x]);
}

bool Tableau::isProcessed(LVRef v) const {
    return varTypes.size() > getVarId(v) && varTypes[getVarId(v)] != VarType::NONE;
}

void Tableau::pivot(LVRef bv, LVRef nv) {
    assert(isBasic(bv));
    assert(isNonBasic(nv));
    varTypes[getVarId(bv)] = VarType::NONBASIC;
    varTypes[getVarId(nv)] = VarType::BASIC;
    assert(cols[nv.x]);
    assert(!cols[bv.x]);
    // compute the polynomial for nv
    assert(rows[bv.x]);
    assert(!rows[nv.x]);
    {
        // bv = (rest + coeff * nv) / den  =>  nv = (den * bv - rest) / coeff
        Row & row = getMutableRow(bv);
        FastInteger coeff = row.removeVar(nv);
        for (auto & term : row.terms) {
            term.coeff.negate();
        }
        auto pos = std::lower_bound(row.terms.begin(), row.terms.end(), bv,
                                    [](Row::Term const & term, LVRef v) { return term.var.x < v.x; });
        row.terms.insert(pos, Row::Term{bv, std::move(row.den)});
        row.den = std::move(coeff);
        if (isNegative(row.den)) {
            for (auto & term : row.terms) {
                term.coeff.negate();
            }
            row.den.negate();
        }
        // The greatest common divisor stays 1, as the set of the coefficients and den is the same up to sign
        assert(row.isWellFormed());
    }

    // remove row for bv, add row for nv
    moveRowFromTo(bv, nv);
    // move the column from nv tto bv
    moveColFromTo(nv, bv);

    Row const & nvRow = getRow(nv);
    // update column information regarding this one row
    for (auto & term : nvRow) {
        auto var = term.var;
        assert(cols[var.x]);
        removeRowFromColumn(bv, var);
        addRowToColumn(nv, var);
    }

    // for all (active) rows containing nv, substitute
    for (auto rowVar : getColumn(bv)) {
        if (rowVar == nv || isQuasiBasic(rowVar)) { continue; }
        // update the rows
        auto & row = getMutableRow(rowVar);
        auto const nvCoeff = row.removeVar(nv);
        substitute(
            row, nvCoeff, nvRow,
            // informAdded
            [this, bv, rowVar](LVRef addedVar) {
                if (addedVar == bv) { return; }
                assert(cols[addedVar.x]);
                assert(!contains(getColumn(addedVar), rowVar));
                addRowToColumn(rowVar, addedVar);
            },
            // informRemoved
            [this, rowVar](LVRef removedVar) {
                assert(cols[removedVar.x]);
                assert(contains(getColumn(removedVar), rowVar));
                removeRowFromColumn(rowVar, removedVar);
            });
    }
    assert(!cols[nv.x]);
    assert(cols[bv.x]);
    assert(!rows[bv.x]);
    assert(rows[nv.x]);
}

void Tableau::clear() {
    this->rows.clear();
    this->cols.clear();
    this->varTypes.clear();
}

bool Tableau::isBasic(LVRef v) const {
    return varTypes.size() > getVarId(v) && varTypes[getVarId(v)] == VarType::BASIC;
}
bool Tableau::isNonBasic(LVRef v) const {
    return varTypes.size() > getVarId(v) && varTypes[getVarId(v)] == VarType::NONBASIC;
}
bool Tableau::isQuasiBasic(LVRef v) const {
    return varTypes.size() > getVarId(v) && varTypes[getVarId(v)] == VarType::QUASIBASIC;
}

void Tableau::print() const {
    std::cout << "Rows:\n";
    for (unsigned i = 0; i != rows.size(); ++i) {
        if (!rows[i]) { continue; }
        std::cout << "Var of the row: " << i << ';';
        for (auto const & term : this->getRow(LVRef{i})) {
            std::cout << "( " << term.coeff << " | " << term.var.x << " ) ";
        }
        std::cout << "/ " << this->getRow(LVRef{i}).getDen();
        std::cout << '\n';
    }
    std::cout << '\n';
    std::cout << "Columns:\n";
    for (unsigned i = 0; i != cols.size(); ++i) {
        if (!cols[i]) { continue; }
        std::cout << "Var of the column: " << i << "; Contains: ";
        for (auto var : getColumn(LVRef{i})) {
            std::cout << var.x << ' ';
        }
        std::cout << '\n';
    }
    std::cout << '\n';
}

bool Tableau::checkConsistency() const {
    bool res = true;
    for (unsigned i = 0; i < cols.size(); ++i) {
        LVRef var{i};
        if (isNonBasic(var)) {
            res &= (cols[i] != nullptr);
            assert(res);
            for (auto row : *cols[i]) {
                res &= this->getRow(row).contains(var);
                assert(res);
            }
        } else {
            assert(!cols[i]);
        }
    }

    for (unsigned i = 0; i < rows.size(); ++i) {
        LVRef var{i};
        if (isQuasiBasic(var)) { continue; }
        if (!rows[i]) {
            assert(isNonBasic(var));
            continue;
        }
        res &= isBasic(var);
        assert(res);
        for (auto const & term : *rows[i]) {
            auto termVar = term.var;
            res &= isNonBasic(termVar) && cols[termVar.x];
            assert(res);
            res &= contains(getColumn(termVar), var);
            assert(res);
        }
    }
    return res;
}

// Makes sures the representing polynomial of this row contains only nonbasic variables
void Tableau::normalizeRow(LVRef v) {
    assert(isQuasiBasic(v)); // Do not call this for non quasi rows
    Row & row = getMutableRow(v);
    std::vector<LVRef> toEliminate;
    for (auto const & term : row) {
        if (isQuasiBasic(term.var)) {
            normalizeRow(term.var);
            toEliminate.push_back(term.var);
        }
        if (isBasic(term.var)) { toEliminate.push_back(term.var); }
    }
    for (LVRef var : toEliminate) {
        auto const coeff = row.removeVar(var);
        substitute(row, coeff, getRow(var), [](LVRef) {}, [](LVRef) {});
    }
}

template<typename ADD, typename REM>
void Tableau::substitute(Row & row, FastInteger const & coeff, Row const & varRow, ADD informAdded,
                         REM informRemoved) {
    // row = (rest + coeff * var) / den, var = varRest / varDen
    //   => row = (varDen/g * rest + coeff/g * varRest) / (den * varDen/g), where g = gcd(coeff, varDen)
    FastInteger const g = gcd(coeff, varRow.den);
    FastInteger const rowMul = divExact(varRow.den, g);
    FastInteger const varMul = divExact(coeff, g);
    bool const scaleRow = not rowMul.isOne();
    tmp_storage.clear();
    tmp_storage.reserve(row.size() + varRow.size());
    auto it = row.terms.begin();
    auto const end = row.terms.end();
    auto varIt = varRow.terms.begin();
    auto const varEnd = varRow.terms.end();
    while (it != end or varIt != varEnd) {
        if (varIt == varEnd or (it != end and it->var.x < varIt->var.x)) {
            if (scaleRow) { it->coeff *= rowMul; }
            tmp_storage.push_back(std::move(*it));
            ++it;
        } else if (it == end or varIt->var.x < it->var.x) {
            tmp_storage.push_back({varIt->var, varMul * varIt->coeff});
            informAdded(varIt->var);
            ++varIt;
        } else {
            if (scaleRow) { it->coeff *= rowMul; }
            it->coeff.addMul(varMul, varIt->coeff);
            if (it->coeff.isZero()) {
                informRemoved(it->var);
            } else {
                tmp_storage.push_back(std::move(*it));
            }
            ++it;
            ++varIt;
        }
    }
    std::swap(row.terms, tmp_storage);
    if (scaleRow) { row.den *= rowMul; }
    row.reduce();
    assert(row.isWellFormed());
}

// Eliminates basic variables from representation of this row.
void Tableau::quasiToBasic(LVRef v) {
    assert(isQuasiBasic(v));
    normalizeRow(v);
    for (auto const & term : getRow(v)) {
        addRowToColumn(v, term.var);
    }
    varTypes[getVarId(v)] = VarType::BASIC;
    assert(isBasic(v));
    simplex_assert(checkConsistency());
}

void Tableau::basicToQuasi(LVRef v) {
    assert(isBasic(v));
    varTypes[getVarId(v)] = VarType::QUASIBASIC;
    assert(isQuasiBasic(v));

    Row const & row = getRow(v);
    for (auto & term : row) {
        assert(isNonBasic(term.var));
        removeRowFromColumn(v, term.var);
    }
    simplex_assert(checkConsistency());
}

void Tableau::ensureTableauReadyFor(LVRef v) {
    auto id = getVarId(v);
    while (cols.size() <= id) {
        cols.emplace_back();
    }
    while (rows.size() <= id) {
        rows.emplace_back();
    }
    while (varTypes.size() <= id) {
        varTypes.push_back(VarType::NONE);
    }
}
} // namespace opensmt
